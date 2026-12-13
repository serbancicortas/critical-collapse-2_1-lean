module

public import CriticalCollapse.Proofs.Skel.RR_65_N_INPUTS
public import CriticalCollapse.Proofs.Skel.RR_F1_CH
public import CriticalCollapse.Proofs.RrChainA.ParameterSource
public import CriticalCollapse.Proofs.FrontierSIDES.Source

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.Skel
open Set Elem RrChainA RrChainB

noncomputable def rr65CHRange {n : ℕ} {Λ eta : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hEta : eta ∈ Ioc (0 : ℝ) ((6*(n:ℝ)-1)/(160*(n:ℝ)^2))) : ℝ × ℝ :=
  let L1 := rrF1L1_source hn hΛ
  let params := rrP_source hn hΛ hEta.1
  let cut := params.choose_spec.2.2.choose_spec.2.choose_spec.2.choose_spec.2
  let B1 := rr64B1_constructedSourceContract hn hΛ 0 le_rfl
  let sides := (FrontierSIDES.rr64b2Sides_source hn hΛ).choose_spec.2 eta hEta
  let U2 := min B1.choose sides.choose
  let e2 := min (min B1.choose_spec.2.choose sides.choose_spec.2.choose) (1/3184 : ℝ)
  (min (min params.choose L1.choose_spec.2.choose) U2,
   min (min cut.choose L1.choose_spec.2.choose_spec.2.choose) e2)

def RR65ReadClause : Prop :=
  ∀ (n : ℕ) (Λ : ℝ) (hn : 4 ≤ n) (hΛ : Λ < 0),
  ∀ (eta : ℝ) (hEta : eta ∈ Ioc (0 : ℝ) ((6*(n:ℝ)-1)/(160*(n:ℝ)^2))),
    let z := rr65CHRange hn hΛ hEta
    ∀ k : RR65N.Run,
      RR_F1_L4 z.1 z.2 eps1 (fun _ _ => RR65N.footprint k)

end CriticalCollapse.Skel

namespace CriticalCollapse.Skel
open Set Elem NCData Rrx294 RrChainA RrChainC

def RR65SeamGauge : Prop :=
  ∀ (n : ℕ) (Λ : ℝ) (hn : 4 ≤ n) (hΛ : Λ < 0),
  ∀ (lo hi : ℝ), 0 < lo →
    let Cκ := Real.log 2 + max |Real.log lo| |Real.log hi| +
      (Real.log (2*(n:ℝ)) + 8*Real.log 2)
    ∀ (eta : ℝ) (hEta : eta ∈ Ioc (0 : ℝ) ((6*(n:ℝ)-1)/(160*(n:ℝ)^2))),
    let z := rr65CHRange hn hΛ hEta
    ∀ uIn ∈ Ico (-z.1) 0, ∀ eps ∈ Ioo (0:ℝ) (min z.2 (eps1 uIn)),
      let c := b0c n
      let t := uEps eps
      let v := epsilonSeam c Λ eps
      let N := Icc uIn t
      let p := 1-(cEps c eps)^2
      let q := 1/(2*(n:ℝ))
      ∀ H ∈ Icc (-Real.log 2) (Real.log 2), ∀ J ∈ Icc lo hi,
        let jH := Real.exp H * (p*(-v)^(p-1))
        let jt := J * (q*(-v)^(q-1))
        let κ := Real.log (jH/jt)
        0 < jH ∧ 0 < jt ∧ |κ| ≤ Cκ ∧
        (∀ O : ℝ → ℝ, (∀ u ∈ N, 0 < O u) →
          EqOn (fun u => Real.log (O u/jt)) (fun u => κ + Real.log (O u/jH)) N ∧
          ∀ j : ℕ, 0 < j → ∀ u ∈ N,
            iteratedDerivWithin j (fun x => Real.log (O x/jt)) N u =
            iteratedDerivWithin j (fun x => Real.log (O x/jH)) N u) ∧
        ∀ y : ℝ, y/jt = Real.exp κ*(y/jH) ∧ |y/jt| ≤ Real.exp Cκ*|y/jH|

/-- RR-F1-L4 v2. -/
def RR_F1_L4_Run : Prop :=
  RR65N.InputSpec ∧ (∀ (k : RR65N.Run) (x : RR65SeamRead),
    x ∈ RR65N.footprint k → RR65AllowedSeamRead x) ∧ RR65SeamGauge

end CriticalCollapse.Skel
