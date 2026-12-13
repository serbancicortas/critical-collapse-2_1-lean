module
public meta import Lean.Elab.Tactic
@[expose] public section
namespace CriticalCollapse.Cond.FirstStrip

/-- A proof on the parameters and fields of one prescribed development implies
the quantified result. Keeping the case as a proposition lets the component
lemmas use the exact dependent chart definitions from the audited interface. -/
structure Reduction (result : Prop) where
  obligation : Prop
  close : obligation → result

structure TwoCases (result : Prop) where
  first : Prop
  second : Prop
  close : first → second → result

/-- Marks the end of the local parameters, including chart definitions. -/
def Conclusion (p : Prop) : Prop := p

open Lean Meta Elab Tactic in
/-- Infer the premise of a reduction by universally generalizing the local case. -/
elab "generalize_strip_case " rule:ident " after " lastArg:ident : tactic => withMainContext do
  let last := (← (← getFVarId lastArg).getDecl).index
  let premise := mkFVar (← getFVarId rule)
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let locals := (← getLCtx).foldl (init := ([] : List LocalDecl)) (fun ds d => d :: ds) |>.reverse |>.filter (fun d => last < d.index && !d.isAuxDecl)
  let telescope := locals.toArray.map (fun d => mkFVar d.fvarId)
  let arguments := (locals.filter (fun d => !d.isLet)).toArray.map (fun d => mkFVar d.fvarId)
  let closed ← mkForallFVars telescope (mkApp (mkConst ``Conclusion) target) (usedLetOnly := false)
  let premiseType ← instantiateMVars (← inferType premise)
  unless premiseType.isMVar do throwError "expected a new strip obligation"
  premiseType.mvarId!.assign closed
  goal.assign (mkAppN premise arguments)
  replaceMainGoal []

open Lean Meta Elab Tactic in
/-- Open the case telescope, preserving the names of the prescribed fields. -/
elab "intro_strip_case" : tactic => do
  let goal ← getMainGoal
  let mut type ← withConfig (fun cfg => {cfg with zeta := false}) (whnf (← goal.getType))
  let mut count := 0
  while type.isForall || type.isLet do
    type := if type.isForall then type.bindingBody! else type.letBody!
    count := count + 1
  unless type.isAppOf ``Conclusion do throwError "expected the marked strip conclusion"
  let (_, goal) ← goal.introNP count
  replaceMainGoal [← goal.change (← goal.getType).appArg!]

end CriticalCollapse.Cond.FirstStrip
