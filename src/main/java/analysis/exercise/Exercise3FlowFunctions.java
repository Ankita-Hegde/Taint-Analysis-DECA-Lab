package analysis.exercise;

import analysis.TaintAnalysisFlowFunctions;
import analysis.VulnerabilityReporter;
import analysis.fact.DataFlowFact;
import com.google.common.collect.Sets;
import heros.FlowFunction;
import sootup.core.jimple.basic.Local;
import sootup.core.jimple.basic.Value;
import sootup.core.jimple.common.expr.AbstractInstanceInvokeExpr;
import sootup.core.jimple.common.ref.JInstanceFieldRef;
import sootup.core.jimple.common.stmt.JAssignStmt;
import sootup.core.jimple.common.stmt.Stmt;
import sootup.core.model.SootMethod;

import java.util.Collections;
import java.util.Set;

public class Exercise3FlowFunctions extends TaintAnalysisFlowFunctions {

    private final VulnerabilityReporter reporter;

    public Exercise3FlowFunctions(VulnerabilityReporter reporter) {
        this.reporter = reporter;
    }

    @Override
    public FlowFunction<DataFlowFact> getCallFlowFunction(Stmt callSite, SootMethod callee) {
        return fact -> {

            if (fact == DataFlowFact.getZeroInstance()) {
                return Collections.emptySet();
            }

            prettyPrint(callSite, fact);
            Set<DataFlowFact> out = Sets.newHashSet();

            //TODO: Implement Exercise 1c) here
            if (callSite.getInvokeExpr() != null && fact.getVariable() != null) {
                for (int i = 0; i < callSite.getInvokeExpr().getArgCount(); i++) {
                    Value arg = callSite.getInvokeExpr().getArg(i);

                    if (arg.equals(fact.getVariable())) {
                        Local param = callee.getBody().getParameterLocal(i);
                        out.add(new DataFlowFact(param));
                    }
                }
            }

            //TODO: Implement interprocedural part of Exercise 3 here.
            // Field-sensitive interprocedural propagation
            if (fact.getFieldSignature() != null && callSite.getInvokeExpr() != null) {
                for (int i = 0; i < callSite.getInvokeExpr().getArgCount(); i++) {
                    Value arg = callSite.getInvokeExpr().getArg(i);

                    // If the base object is passed as argument
                    if (arg.equals(fact.getVariable())) {
                        Local param = callee.getBody().getParameterLocal(i);

                        out.add(new DataFlowFact(
                                param,
                                fact.getFieldSignature()
                        ));
                    }
                }
            }



            return out;
        };
    }

    public FlowFunction<DataFlowFact> getCallToReturnFlowFunction(final Stmt call, Stmt returnSite) {
        return val -> {

            Set<DataFlowFact> out = Sets.newHashSet();
            out.add(val);
            modelStringOperations(val, out, call);

            if (val == DataFlowFact.getZeroInstance()) {

                //TODO: Implement Exercise 1a) here
                if (call instanceof JAssignStmt &&
                        call.getInvokeExpr() != null &&
                        call.getInvokeExpr().getMethodSignature().getName().equals("getParameter")) {

                    Value leftOp = ((JAssignStmt) call).getLeftOp();
                    if (leftOp instanceof Local) {
                        out.add(new DataFlowFact((Local) leftOp));
                    }
                }


            }
            if (call.toString().contains("executeQuery")) {
                Value arg = call.getInvokeExpr().getArg(0);
                if (val.getVariable().equals(arg)) {
                    reporter.reportVulnerability();
                }
            }
            return out;
        };
    }

    private void modelStringOperations(DataFlowFact fact, Set<DataFlowFact> out, Stmt callSiteStmt) {
        handleCallSite(fact, out, callSiteStmt);

        /*For any call x = var.toString(), if the base variable var is tainted, then x is tainted.*/
        if (callSiteStmt instanceof JAssignStmt && callSiteStmt.toString().contains("toString()")) {
            if (callSiteStmt.getInvokeExpr() instanceof AbstractInstanceInvokeExpr) {
                AbstractInstanceInvokeExpr instanceInvokeExpr = (AbstractInstanceInvokeExpr) callSiteStmt.getInvokeExpr();
                if (fact.getVariable().equals(instanceInvokeExpr.getBase())) {
                    Value leftOp = ((JAssignStmt) callSiteStmt).getLeftOp();
                    if (leftOp instanceof Local) {
                        out.add(new DataFlowFact((Local) leftOp));
                    }
                }
            }
        }
    }

    static void handleCallSite(DataFlowFact fact, Set<DataFlowFact> out, Stmt callSiteStmt) {
        if (callSiteStmt instanceof JAssignStmt && callSiteStmt.toString().contains("java.lang.StringBuilder append(") && callSiteStmt.getInvokeExpr() instanceof AbstractInstanceInvokeExpr) {
            Value arg0 = callSiteStmt.getInvokeExpr().getArg(0);
            Value base = ((AbstractInstanceInvokeExpr) callSiteStmt.getInvokeExpr()).getBase();
            /*Does the propagated value match the first parameter of the append call or the base variable*/
            if (fact.getVariable().equals(arg0) || fact.getVariable().equals(base)) {
                /*Yes, then taint the left side of the assignment*/
                Value leftOp = ((JAssignStmt) callSiteStmt).getLeftOp();
                if (leftOp instanceof Local) {
                    out.add(new DataFlowFact((Local) leftOp));
                }
            }
        }
    }

    @Override
    public FlowFunction<DataFlowFact> getNormalFlowFunction(final Stmt curr, Stmt succ) {
        return fact -> {
            prettyPrint(curr, fact);
            Set<DataFlowFact> out = Sets.newHashSet();
            out.add(fact);

            //TODO: Implement Exercise 1b) here
            if (curr instanceof JAssignStmt && fact != DataFlowFact.getZeroInstance()) {
                JAssignStmt assign = (JAssignStmt) curr;

                Value right = assign.getRightOp();
                Value left = assign.getLeftOp();

                if (right.equals(fact.getVariable()) && left instanceof Local) {
                    out.add(new DataFlowFact((Local) left));
                }
            }

            //TODO: Implement cases for field load and field store statement of Exercise 3) here

            if (curr instanceof JAssignStmt && fact != DataFlowFact.getZeroInstance()) {
                JAssignStmt assign = (JAssignStmt) curr;

                // x.f = y
                if (assign.getLeftOp() instanceof JInstanceFieldRef) {
                    JInstanceFieldRef fieldRef = (JInstanceFieldRef) assign.getLeftOp();

                    if (assign.getRightOp().equals(fact.getVariable()) &&
                            fieldRef.getBase() instanceof Local) {

                        out.add(new DataFlowFact(
                                (Local) fieldRef.getBase(),
                                fieldRef.getFieldSignature()
                        ));
                    }
                }
                // y = x.f
                if (assign.getRightOp() instanceof JInstanceFieldRef &&
                        fact.getFieldSignature() != null) {

                    JInstanceFieldRef fieldRef = (JInstanceFieldRef) assign.getRightOp();

                    if (fieldRef.getBase().equals(fact.getVariable()) &&
                            fieldRef.getFieldSignature().equals(fact.getFieldSignature())) {

                        Value left = assign.getLeftOp();
                        if (left instanceof Local) {
                            out.add(new DataFlowFact((Local) left));
                        }
                    }
                }
            }


                return out;
        };
    }

    @Override
    public FlowFunction<DataFlowFact> getReturnFlowFunction(Stmt callSite, SootMethod callee, Stmt exitStmt, Stmt retSite) {
        return fact -> {
            prettyPrint(callSite, fact);
            return Collections.emptySet();
        };
    }

}
