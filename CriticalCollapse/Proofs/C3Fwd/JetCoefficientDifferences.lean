module

public import CriticalCollapse.Proofs.GtCore148.HigherAlgebra
public import CriticalCollapse.Proofs.GtCt14d.SourceJets
public import CriticalCollapse.Proofs.Goursat.Nonlinearity

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set GtCt14 GtCore148 Loc4b

/-- Graph node P53G-CONV, reciprocal telescope in the mixed induction
(P52-GAPS L261–266): all ordered reciprocal jets inherit the same
difference factor from bounded radius jets and a positive radius gap.
The coefficient is fixed before the domain, fields and error factor. -/
theorem p53gConv_inverse_jet_difference (n : ℕ) (r₀ C : ℝ)
    (hr₀ : 0 < r₀) (hC : 0 ≤ C) :
    ∃ K ≥ 0, ∀ (D : Set (ℝ × ℝ)), UniqueDiffOn ℝ D →
    ∀ f g : ℝ × ℝ → ℝ,
    ContDiffOn ℝ n f D → ContDiffOn ℝ n g D →
    JetDist n D f (fun _ => 0) C → JetDist n D g (fun _ => 0) C →
    (∀ p ∈ D, r₀ ≤ f p) → (∀ p ∈ D, r₀ ≤ g p) →
    ∀ ρ ≥ 0, JetDist n D f g (C*ρ) →
      JetDist n D (fun p => (f p)⁻¹) (fun p => (g p)⁻¹) (K*ρ) := by
  obtain ⟨B,hB,hInv⟩ := gt22_inverseJets_uniform n r₀ C hr₀ hC
  let A := (2:ℝ)^n*B*B
  let K := (2:ℝ)^n*A*C
  refine ⟨K,by dsimp [K,A]; positivity,?_⟩
  intro D hD f g cf cg bf bg hf hg ρ hρ hd
  have nf : ∀ p ∈ D, f p ≠ 0 := fun p hp => (hr₀.trans_le (hf p hp)).ne'
  have ng : ∀ p ∈ D, g p ≠ 0 := fun p hp => (hr₀.trans_le (hg p hp)).ne'
  have ci := cf.inv nf
  have cj := cg.inv ng
  have bi := hInv D hD f cf bf hf
  have bj := hInv D hD g cg bg hg
  have bij := jetBound_mul hD hB hB ci cj bi bj
  have hdiff := jetDist_sub hD cg cf hd.symm
  have hprod := jetDist_mul hD (by norm_num : (0:ℝ) ≤ 0) (mul_nonneg hC hρ)
    (ci.mul cj) (ci.mul cj) (cg.sub cf) contDiffOn_const bij
    (JetDist.refl (f := fun _ => (0:ℝ)) (n := n) le_rfl)
    (JetDist.refl (f := fun p => (f p)⁻¹*(g p)⁻¹) (n := n) le_rfl) hdiff
  have hbound : JetDist n D (fun p => (f p)⁻¹-(g p)⁻¹) (fun _ => 0) (K*ρ) := by
    have he : EqOn (fun p => f⁻¹ p*g⁻¹ p*(g p-f p))
        (fun p => (f p)⁻¹-(g p)⁻¹) D := by
      intro p hp
      dsimp only [Pi.inv_apply]
      field_simp [nf p hp,ng p hp]
      <;> ring
    have hh := hprod.congr he
      (show EqOn (fun p => f⁻¹ p*g⁻¹ p*0) (fun _ => (0:ℝ)) D from fun p hp => mul_zero _)
    convert hh using 1
    dsimp [K,A]
    ring
  exact jetDist_of_sub hD ci cj hbound

/-- Graph node P53G-CONV, exponential mixed jets (P52-GAPS L250,L268):
the exponential is Lipschitz through every finite ordered derivative
order on bounded classical jets. One coefficient works for every
nonnegative error factor, and no higher derivative is required. -/
theorem p53gConv_exp_jet_difference (n : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ K ≥ 0, ∀ (D : Set (ℝ × ℝ)), UniqueDiffOn ℝ D →
    ∀ f g : ℝ × ℝ → ℝ,
    ContDiffOn ℝ n f D → ContDiffOn ℝ n g D →
    JetDist n D f (fun _ => 0) C → JetDist n D g (fun _ => 0) C →
    ∀ ρ ≥ 0, JetDist n D f g (C*ρ) →
      JetDist n D (fun p => Real.exp (f p)) (fun p => Real.exp (g p)) (K*ρ) := by
  induction n with
  | zero =>
    refine ⟨Real.exp C*C,by positivity,?_⟩
    intro D hD f g cf cg bf bg ρ hρ hd p hp
    exact (Goursat.abs_exp_sub_exp_le (by simpa using bf p hp)
      (by simpa using bg p hp)).trans
      (by have hm := mul_le_mul_of_nonneg_left (hd p hp) (Real.exp_pos C).le
          nlinarith only [hm])
  | succ n ih =>
    obtain ⟨A,hA,hprev⟩ := ih
    obtain ⟨B,hB,hExp⟩ := gt22_expJets_uniform n C (Real.exp C) hC (Real.exp_pos C).le
    let K := max A ((2:ℝ)^n*(B*C+C*A))
    have hK : 0 ≤ K := hA.trans (le_max_left _ _)
    refine ⟨K,hK,?_⟩
    intro D hD f g cf cg bf bg ρ hρ hd
    have cfN : ContDiffOn ℝ n f D := cf.of_le (by norm_cast; omega)
    have cgN : ContDiffOn ℝ n g D := cg.of_le (by norm_cast; omega)
    have hdN := hprev D hD f g cfN cgN bf.lower bg.lower ρ hρ hd.lower
    have be := hExp D hD f cfN bf.lower (fun p hp => Real.exp_le_exp.mpr
      ((le_abs_self _).trans (by simpa using bf.zero p hp)))
    have hAK : A*ρ ≤ K*ρ := mul_le_mul_of_nonneg_right (le_max_left _ _) hρ
    have hpder (d : Bool) :
        JetDist n D (pd D d (fun p => Real.exp (f p)))
          (pd D d (fun p => Real.exp (g p))) (K*ρ) := by
      have hm := jetDist_mul hD (mul_nonneg hA hρ) (mul_nonneg hC hρ)
        cfN.exp cgN.exp (pd_contDiffOn hD cf d) (pd_contDiffOn hD cg d)
        be (bg.pd_zero d) hdN (hd.pd d)
      have hh : (2:ℝ)^n*(B*(C*ρ)+C*(A*ρ)) ≤ K*ρ := by
        have hb := mul_le_mul_of_nonneg_right (le_max_right A ((2:ℝ)^n*(B*C+C*A))) hρ
        dsimp [K]
        nlinarith only [hb]
      exact (hm.mono hh).congr
        (fun p hp => (pd_exp hD (cf.differentiableOn (by simp)) d hp).symm)
        (fun p hp => (pd_exp hD (cg.differentiableOn (by simp)) d hp).symm)
    exact ⟨(fun p hp => (hdN.zero p hp).trans hAK),
      by simpa only [pd,ite_true] using hpder true,
      by simpa only [pd,Bool.false_eq_true,ite_false] using hpder false⟩

end CriticalCollapse.C3Fwd
