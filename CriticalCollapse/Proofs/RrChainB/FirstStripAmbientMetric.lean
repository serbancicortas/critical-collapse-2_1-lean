module

public import CriticalCollapse.Proofs.RrChainB.FirstStripStrongComparisons
public import CriticalCollapse.Proofs.RrChainB.FirstStripPowerMetric
public import CriticalCollapse.Proofs.RrChainA.TableActual
public import CriticalCollapse.Proofs.Rrx294.Parameters
public import CriticalCollapse.Proofs.Eps290.Approximate

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData Elem EpsChainB RrChainA Rrx294

/-- Graph node RR-64-B1 (B1-C0): restrict the ambient bootstrap
coefficients to the actual first strip and obtain the three
uniform two-sided metric bounds in the power chart. -/
theorem rr64B1_ambientPowerMetric {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (Cγ Cd : ℝ) (hCγ : 0 ≤ Cγ) (hCd : 0 ≤ Cd) :
    ∃ U > 0, ∃ lo > 0, ∃ hi > 0,
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioc (0:ℝ) (1/16),
      let d := cEps c eps
      let a := d^2
      let b := 1-a
      let m := 1/(2*b)
      let S := {p : ℝ × ℝ | p ∈ regionIIEps uIn (uEps eps) c Λ eps ∧
        p.2 ≤ vCurveEps c Λ eps (uEps eps)}
      let F := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
      let E := F '' S
      let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
      ∀ D : Set (ℝ × ℝ), S ⊆ D →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ D Ω r φ → IsDoubleNullSolution 3 Λ S Ω r φ →
      (∀ p ∈ S,
        |Model2.renormLapse D Ω r p/gammaA d Λ p-1| ≤ Cγ*|p.1|^(2-alphaC d) ∧
        (∃ e, |e| ≤ Cd*|p.1|^(2-alphaC d) ∧ partialV D r p = dvRA d Λ p*(1+e))) →
      let R := r ∘ w
      let L := fun q => Ω (w q)/(b*(-(w q).2)^(b-1))
      ∀ q ∈ E,
        let X := |q.1|
        let W := (|q.2|^(2*m-1)*X^(-a)+X^(2:ℝ))⁻¹
        let T := X^(a+2)+|q.2|^(2*m-1)
        (lo*W ≤ L q/partialV E R q ∧ L q/partialV E R q ≤ hi*W) ∧
        (lo*T ≤ partialV E R q ∧ partialV E R q ≤ hi*T) ∧
        lo*X^a ≤ L q ∧ L q ≤ hi*X^a := by
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by positivity
  let β₀ := (n:ℝ)⁻¹
  obtain ⟨U,hU,gl,hgl,gh,hgh,dl,hdl,dh,hdh,H⟩ :=
    rr64B1_strongComparisons hΛ (inv_pos.mpr hn₀) Cγ Cd hCγ hCd
  let lo := min gl (min dl (gl*dl))
  let hi := max gh (max ((2*(n:ℝ))*dh) ((2*(n:ℝ))*gh*dh))
  refine ⟨U,hU,lo,lt_min hgl (lt_min hdl (mul_pos hgl hdl)),
    hi,hgh.trans_le (le_max_left _ _),?_⟩
  intro c hc uIn hu eps he d a b m S F E w D hSD Ω r φ hD hS hRows R L q hq X W T
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc₀ hc₁ he.1.le he.2
  have ha₀ : 3/4 ≤ a := hShift.2.2.2.1.le
  have ha₁ : a < 1 := hShift.2.2.2.2.1.trans_lt hc₁
  have hd : d ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha₀)
  have hb : 0 < b := sub_pos.mpr ha₁
  have hgap : (2*(n:ℝ))⁻¹ ≤ b := by
    have hEq : 1-c^2 = (2*(n:ℝ))⁻¹ := by rw [hc]; field_simp; ring
    dsimp only [b,a,d]
    linarith only [hEq,hShift.2.2.2.2.1]
  have hm : m ≤ n := by
    apply (div_le_iff₀ (show 0 < 2*b by positivity)).2
    have h := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 2*(n:ℝ) by positivity)
    rw [mul_inv_cancel₀ (by positivity : 2*(n:ℝ) ≠ 0)] at h
    linarith only [h]
  have hβ : β₀ ≤ 2-alphaC d := by
    have hEq : 2-alphaC d = b*(a+2) := by dsimp [b,a,alphaC]; ring
    have hAlgebra := mul_nonneg hb.le (show 0 ≤ a by positivity)
    rw [hEq]
    have H : β₀ = 2*(2*(n:ℝ))⁻¹ := by dsimp [β₀]; field_simp
    rw [H]
    nlinarith only [hAlgebra,hgap]
  have hCoe (p : ℝ × ℝ) (hp : p ∈ S) :=
    H d ha₀ hβ uIn hu D Ω r p
      (Eps290.regionIIEps_mem_regionII (uEps_neg he.1) hp.1
        (firstStrip_negativeOutgoing hΛ he.1 hd p hp))
      (hRows p hp).1 (hRows p hp).2
  have hReg : DifferentiableOn ℝ r D := hD.2.2.2.1.differentiableOn (by norm_num)
  obtain ⟨hγ,hν,hΩ⟩ := rr64B1_powerMetric hΛ he.1 hd ha₁ hgl hgh hdl hdh hm hS
    (fun p hp => by
      have hv : partialV S r p = partialV D r p :=
        Model2.partialV_subset hSD hS.2.1 hp (hReg p (hSD hp))
      dsimp only
      rw [hv]
      exact hCoe p hp) q hq
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hγ.1
  · exact hγ.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
      (by positivity)).trans hν.1
  · exact hν.2.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (by positivity))
  · exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
      (by positivity)).trans hΩ.1
  · exact hΩ.2.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (by positivity))

end CriticalCollapse.RrChainB
