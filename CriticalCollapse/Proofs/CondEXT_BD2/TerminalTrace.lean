module

public import CriticalCollapse.Proofs.CondEXT_BD2.TerminalLapse
public import CriticalCollapse.Proofs.BondiConv2.Formulas
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.Remainder.ActualBondiChart

@[expose] public section

namespace CriticalCollapse.Cond

open Set Elem Rrx294 P66ExtA
open scoped Topology

/-- The old-coordinate derivative on the terminal trace agrees with the
spacetime partial, including at the endpoints of the common interval. -/
theorem terminal_old_deriv {DB Q : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    {b v : ℝ} {old : Set ℝ}
    (hQ : UniqueDiffOn ℝ Q) (hsub : Q ⊆ DB) (hp : (b,v) ∈ Q)
    (hOld : old ∈ 𝓝 v) (hDB : BondiConv2.fixedUSlice DB b ∈ 𝓝 v)
    (hr : DifferentiableWithinAt ℝ r DB (b,v)) :
    derivWithin (fun z => r (b,z)) old v = partialV Q r (b,v) := by
  rw [derivWithin_of_mem_nhds hOld,
    ← derivWithin_of_mem_nhds (s := BondiConv2.fixedUSlice DB b) hDB]
  have h := BondiConv2.derivWithin_fixedUSlice_eq_partialV (p := (b,v))
    (uniqueDiffWithinAt_of_mem_nhds hDB) hr
  exact h.trans (Model2.partialV_subset hsub hQ hp hr).symm

/-- Realize the terminal lapse-slope contraction for the spacetime fields,
using the old within-domain derivative that defines the prescribed chart. -/
theorem exterior_terminal_logSlope {a W ε q Λ S E shift : ℝ}
    {Ω r φ ΩE rE φE : ℝ × ℝ → ℝ} {DB : Set (ℝ × ℝ)} {old : Set ℝ}
    (hab : a < uEps ε) (hW : 0 < W) (hε : 0 < ε) (hε₄ : ε ≤ 1/4)
    (hq : 0 ≤ q) (hS : 0 < S) (hsmall : 2 * S^2 * |uEps ε| ≤ 1)
    (hE : 0 ≤ E) :
    let b := uEps ε
    let Q := exteriorRectangle a b W
    let L := Icc (0 : ℝ) W
    let ω := fun p => Real.log (Ω p)
    let ωE := fun p => Real.log (ΩE p)
    let γ := fun v => Ω (b,v) / derivWithin (fun z => r (b,z)) old v
    let χ := tildeV ε q |b| γ
    let V := Function.invFunOn χ old
    Q ⊆ DB → IsDoubleNullSolution 3 Λ DB Ω r φ →
    IsDoubleNullSolution 3 Λ Q Ω r φ → IsDoubleNullSolution 3 Λ Q ΩE rE φE →
    (∀ v ∈ L, old ∈ 𝓝 v ∧ BondiConv2.fixedUSlice DB b ∈ 𝓝 v) →
    (∀ v ∈ L, |b|^q / S ≤ Ω (b,v) ∧
      0 < partialV Q r (b,v) ∧ partialV Q r (b,v) ≤ S * |b|^(q+2)) →
    (∀ v ∈ L, ΩE (b,v) = Real.exp (shift + Real.log (Ω (b,V v)))) →
    (∀ v ∈ L, |partialV Q ωE (b,v) - partialV Q ω (b,v)| ≤ E) →
    ∀ v ∈ L, |partialV Q ω (b,v)| ≤ E := by
  intro b Q L ω ωE γ χ V hsub hDB hsol hsolE hneigh hsize hTrace hDiff
  have hx : 0 < |b| := abs_pos.mpr (uEps_neg hε).ne
  have hp (v : ℝ) (hv : v ∈ L) : (b,v) ∈ Q := ⟨⟨hab.le,le_rfl⟩,hv⟩
  have hγEq (v : ℝ) (hv : v ∈ L) : γ v = Ω (b,v) / partialV Q r (b,v) := by
    dsimp only [γ]
    rw [terminal_old_deriv hsol.2.1 hsub (hp v hv) (hneigh v hv).1 (hneigh v hv).2
      (hDB.2.2.2.1.differentiableOn (by norm_num) _ (hsub (hp v hv)))]
  have slice {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F Q) :
      ContinuousOn (fun v => F (b,v)) L :=
    hF.comp (continuousOn_const.prodMk continuousOn_id) hp
  have hrV : ContDiffOn ℝ 3 (partialV Q r) Q := Calc.contDiffOn_partialV hsol.2.1 hsol.2.2.2.1
  have hγcont : ContinuousOn γ L :=
    ((slice hsol.2.2.1.continuousOn).div (slice hrV.continuousOn)
      (fun v hv => (hsize v hv).2.1.ne')).congr hγEq
  have hγlo (v : ℝ) (hv : v ∈ L) : (S^2)⁻¹ / |b|^2 ≤ γ v := by
    obtain ⟨hΩ,hvPos,hvHi⟩ := hsize v hv
    rw [hγEq v hv]
    apply (le_div_iff₀ hvPos).2
    calc
      _ ≤ ((S^2)⁻¹ / |b|^2) * (S * |b|^(q+2)) := by gcongr
      _ = |b|^q / S := by
        rw [Real.rpow_add hx,Real.rpow_two]
        field_simp
      _ ≤ _ := hΩ
  have hLog : ContDiffOn ℝ 3 ω Q :=
    hsol.2.2.1.log (fun z hz => (hsol.2.2.2.2.2.1 z hz).ne')
  have hLogE : ContDiffOn ℝ 3 ωE Q :=
    hsolE.2.2.1.log (fun z hz => (hsolE.2.2.2.2.2.1 z hz).ne')
  have dV {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 3 F Q) (v : ℝ) (hv : v ∈ L) :
      HasDerivWithinAt (fun v => F (b,v)) (partialV Q F (b,v)) L v :=
    Calc.hasDerivWithinAt_slice_partialV (p := (b,v)) ⟨hab.le,le_rfl⟩
      (hF.differentiableOn (by norm_num) _ (hp v hv))
  exact terminal_logSlope_of_tildeV hW hε hε₄ hq (sq_pos_of_pos hS) hsmall
    (fun v hv => mem_of_mem_nhds (hneigh v hv).1) hγcont hγlo hE (dV hLog) (dV hLogE)
    (slice (Calc.contDiffOn_partialV (n := 2) hsol.2.1 hLog).continuousOn)
    (fun v hv => by change Real.log (ΩE (b,v)) = _; rw [hTrace v hv, Real.log_exp])
    hDiff

end CriticalCollapse.Cond
