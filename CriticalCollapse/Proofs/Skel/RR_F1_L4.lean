module

public import CriticalCollapse.Proofs.RrChainA.ParameterSource
public import CriticalCollapse.Proofs.Skel.RR_F1_CH

@[expose] public section

namespace CriticalCollapse.Skel

open Set

set_option autoImplicit false

inductive RR65Field
  | radius
  | scalar
  | logLapse
  deriving DecidableEq

inductive RR65Chart
  | vEps
  | vTilde
  | vHat
  deriving DecidableEq

/-- A read made on the seam. For a transversal read, `chart` records
where the datum was obtained. -/
inductive RR65SeamRead
  | tangential (field : RR65Field) (order : Nat)
  | transversal (field : RR65Field) (order : Nat) (chart : RR65Chart)
  | bondiInvariant
  | lapseShiftConstant
  deriving DecidableEq

/-- Tangential reads allow every order. Direct first-order transversal
reads in the RR-P `Ṽ` chart are limited to radius and scalar. A
second-order transversal read must come from the corrected `V̂` chart
via (3.2) of RR-F1-CH. The lapse-shift read is the seam constant
`log(dV̂/dṼ)`. -/
def RR65AllowedSeamRead : RR65SeamRead → Prop
  | .tangential _ _ => True
  | .transversal .radius 1 .vTilde => True
  | .transversal .scalar 1 .vTilde => True
  | .transversal _ 2 .vHat => True
  | .bondiInvariant => True
  | .lapseShiftConstant => True
  | _ => False

/-- RR-F1-L4 (RR-F1-DOWNSTREAM §4). Supply the inherited RR-P cutoffs
`uRR` and `epsRR`, the cutoff function `CriticalCollapse.Elem.eps1`,
and the read family for the RR-65-2 or RR-65-4 run under consideration.
At each admissible `(uIn, eps)`, `readsOnN uIn eps` is that run's set
of reads on `N = {V = V_eps, uIn ≤ u ≤ u_eps}`. -/
def RR_F1_L4 (uRR epsRR : ℝ) (eps1 : ℝ → ℝ)
    (readsOnN : ℝ → ℝ → Set RR65SeamRead) : Prop :=
  ∀ uIn ∈ Ico (-uRR) 0,
    ∀ eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn)),
      ∀ read, read ∈ readsOnN uIn eps → RR65AllowedSeamRead read

end CriticalCollapse.Skel
