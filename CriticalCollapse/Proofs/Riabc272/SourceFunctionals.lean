module

public import CriticalCollapse.Proofs.Riabc272.Functionals
public import CriticalCollapse.Proofs.Energy2.EnergyIdentity

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set MeasureTheory CentreExt DoubleNull GarfExact Ri211

/-- Graph node RIA-BC, normalized energy: away from
Gamma the affine definition of e_1 is exactly the source energy divided by v-u. -/
theorem riaBc_energyAverage_eq {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hp : p.1 < p.2) :
    energyAverage D f p = energy D f p/(p.2-p.1) := by
  rw [energyAverage,riaBc_averageV_eq hp,riaBc_averageU_eq hp,← add_div]
  rfl

/-- Graph node RIA-BC, normalized radius:
FTC identifies the affine definition of rho-hat with r/(v-u) off Gamma. -/
theorem riaBc_radiusAverage_eq {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 1 r D) {p : ℝ × ℝ}
    (hp : p.1 < p.2) (htri : centreTriangle p.1 p.2 ⊆ D) (hc : r (p.1,p.1) = 0) :
    radiusAverage D r p = r p/(p.2-p.1) := by
  rw [radiusAverage,riaBc_averageV_eq hp]
  have he := Energy2.integral_partialV_segment hD hr
    (a := p.1) (b := p.2) (u := p.1)
    (by simpa only [uIcc_of_le hp.le] using
      (fun (t : ℝ) (ht : t ∈ Icc p.1 p.2) => htri (show (p.1,t) ∈ centreTriangle p.1 p.2 from ⟨le_rfl,ht.1,ht.2⟩)))
  simpa only [hc,sub_zero,Prod.mk.eta] using congrArg (fun x => x/(p.2-p.1)) he

/-- Graph node RIA-BC, truncation discharge:
a lower bound for the outgoing derivative gives the same lower bound for
its affine average, including on Gamma. -/
theorem riaBc_radiusAverage_lower {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) {p : ℝ × ℝ} {m : ℝ}
    (hp : p.1 ≤ p.2) (htri : centreTriangle p.1 p.2 ⊆ D)
    (hb : ∀ q ∈ centreTriangle p.1 p.2, m ≤ partialV D r q) :
    m ≤ radiusAverage D r p := by
  have hmap : ∀ t ∈ Icc (0:ℝ) 1,
      (p.1,p.1+t*(p.2-p.1)) ∈ centreTriangle p.1 p.2 := by
    intro t ht
    exact ⟨le_rfl,by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hp)],
      by nlinarith [mul_nonneg (by linarith only [ht.2] : 0 ≤ 1-t) (sub_nonneg.mpr hp)]⟩
  have hcont := ((contDiffOn_partialV (n := 1) hr hD).continuousOn).comp
    (by fun_prop : ContinuousOn (fun t : ℝ => (p.1,p.1+t*(p.2-p.1))) (Icc 0 1))
    (fun t ht => htri (hmap t ht))
  have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
    intervalIntegrable_const (hcont.intervalIntegrable_of_Icc (by norm_num))
    (fun t ht => hb _ (hmap t ht))
  simpa only [intervalIntegral.integral_const,sub_zero,one_smul,radiusAverage,averageV,Function.comp_apply] using h

/-- Graph node RIA-BC, F-RIA-2: both 1/8
truncations are inactive once the outgoing derivative is at least 1/4 on
the point's centre triangle. -/
theorem riaBc_truncations_inactive {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) {p : ℝ × ℝ}
    (hp : p.1 ≤ p.2) (htri : centreTriangle p.1 p.2 ⊆ D)
    (hb : ∀ q ∈ centreTriangle p.1 p.2, 1/4 ≤ partialV D r q) :
    max (radiusAverage D r p) (1/8) = radiusAverage D r p ∧
      max (partialV D r p) (1/8) = partialV D r p := by
  have ha := riaBc_radiusAverage_lower hD hr hp htri hb
  have hv := hb p ⟨le_rfl,hp,le_rfl⟩
  exact ⟨max_eq_left (by linarith),max_eq_left (by linarith)⟩

/-- Graph node RIA-BC, source functionals:
when the truncations are inactive, q_1 equals the original normalized A1
energy, q_2 the normalized logarithmic gamma error, and q_3 the normalized
outgoing derivative error. -/
theorem riaBc_functionals_eq {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {c : ℝ} (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D)
    {p : ℝ × ℝ} (hp : p.1 < p.2) (htri : centreTriangle p.1 p.2 ⊆ D)
    (hc : r (p.1,p.1) = 0)
    (hb : ∀ q ∈ centreTriangle p.1 p.2, 1/4 ≤ partialV D r q) :
    bootstrapQ c D Ω r φ 0 p = energy D (fun q => φ q-phi c q) p /
      (r p*|p.1|^((1-c^2)*(3+2*c^2)/2)) ∧
    bootstrapQ c D Ω r φ 1 p =
      |Real.log (Ω p/partialV D r p)-Real.log (gamma c p)|/|p.1|^((2-c^2*(c^2+1))/2) ∧
    bootstrapQ c D Ω r φ 2 p =
      |partialV D r p-1/2|/|p.1|^((2-c^2*(c^2+1))/2) := by
  have hi := riaBc_truncations_inactive hD hr hp.le htri hb
  refine ⟨?_,?_,rfl⟩
  · change energyAverage D (fun q => φ q-phi c q) p /
      (max (radiusAverage D r p) (1/8)*_) = _
    rw [hi.1,riaBc_energyAverage_eq hp,riaBc_radiusAverage_eq hD (hr.of_le (by norm_num)) hp htri hc]
    rw [div_mul_eq_mul_div]
    exact div_div_div_cancel_right₀ (sub_pos.mpr hp).ne' _ _
  · change |Real.log (Ω p/max (partialV D r p) (1/8))-Real.log (gamma c p)|/_ = _
    rw [hi.2]

/-- Graph node RIA-BC, preliminary upper radius bound: an outgoing derivative upper bound passes to rho-hat. -/
theorem riaBc_radiusAverage_upper {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) {p : ℝ × ℝ} {m : ℝ}
    (hp : p.1 ≤ p.2) (htri : centreTriangle p.1 p.2 ⊆ D)
    (hb : ∀ q ∈ centreTriangle p.1 p.2, partialV D r q ≤ m) :
    radiusAverage D r p ≤ m := by
  have hmap : ∀ t ∈ Icc (0:ℝ) 1,
      (p.1,p.1+t*(p.2-p.1)) ∈ centreTriangle p.1 p.2 := by
    intro t ht
    exact ⟨le_rfl,by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hp)],
      by nlinarith [mul_nonneg (by linarith only [ht.2] : 0 ≤ 1-t) (sub_nonneg.mpr hp)]⟩
  have hcont := ((contDiffOn_partialV (n := 1) hr hD).continuousOn).comp
    (by fun_prop : ContinuousOn (fun t : ℝ => (p.1,p.1+t*(p.2-p.1))) (Icc 0 1))
    (fun t ht => htri (hmap t ht))
  have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
    (hcont.intervalIntegrable_of_Icc (by norm_num)) intervalIntegrable_const
    (fun t ht => hb _ (hmap t ht))
  simpa only [intervalIntegral.integral_const,sub_zero,one_smul,radiusAverage,averageV,Function.comp_apply] using h

/-- Graph node RIA-BC, BS3 radius bound and F-RIA-2: the q_3 sublevel and (c2) force 1/4≤d_v r≤3/4,
(v-u)/4≤r≤3(v-u)/4, and both truncations are inactive on G. -/
theorem riaBc_bootstrap_radius {D G : Set (ℝ × ℝ)} {k : ℕ}
    {Λ c K uIn : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution k Λ D Ω r φ) (hGD : G ⊆ D)
    (hG : G ⊆ regionK (c^2) K uIn) (hpast : ∀ p ∈ G, centreTriangle p.1 p.2 ⊆ G)
    (hc : ∀ t, (t,t) ∈ G → r (t,t) = 0) (huIn : uIn < 0)
    (hβ : 0 ≤ (2-c^2*(c^2+1))/2)
    (hsmall : |uIn|^((2-c^2*(c^2+1))/2) ≤ 1/4)
    (h3 : ∀ p ∈ G, bootstrapQ c D Ω r φ 2 p ≤ 1) :
    ∀ p ∈ G, 1/4 ≤ partialV D r p ∧ partialV D r p ≤ 3/4 ∧
      (p.2-p.1)/4 ≤ r p ∧ r p ≤ 3*(p.2-p.1)/4 ∧
      max (radiusAverage D r p) (1/8) = radiusAverage D r p ∧
      max (partialV D r p) (1/8) = partialV D r p := by
  have hr : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le
    (by exact_mod_cast (by have := hs.1; omega : 2 ≤ k+1))
  have hvbounds : ∀ p ∈ G, 1/4 ≤ partialV D r p ∧ partialV D r p ≤ 3/4 := by
    intro p hp
    have hR := hG hp
    have hu : p.1 < 0 := hR.2.1
    have hw : 0 < |p.1|^((2-c^2*(c^2+1))/2) := Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _
    have hqa := (div_le_one hw).mp (h3 p hp)
    have habs : |p.1| ≤ |uIn| := by
      rw [abs_of_neg hu,abs_of_neg huIn]
      linarith only [hR.1]
    have hpow := (Real.rpow_le_rpow (abs_nonneg _) habs hβ).trans hsmall
    have hbound : |partialV D r p-1/2| ≤ 1/4 := hqa.trans hpow
    have hb := abs_le.mp hbound
    constructor <;> linarith
  intro p hp
  have hR := hG hp
  have htri := (hpast p hp).trans hGD
  have hlow := riaBc_radiusAverage_lower hs.2.1 hr hR.2.2.1 htri
    (fun q hq => (hvbounds q (hpast p hp hq)).1)
  have hupp := riaBc_radiusAverage_upper hs.2.1 hr hR.2.2.1 htri
    (fun q hq => (hvbounds q (hpast p hp hq)).2)
  have hinactive := riaBc_truncations_inactive hs.2.1 hr hR.2.2.1 htri
    (fun q hq => (hvbounds q (hpast p hp hq)).1)
  refine ⟨(hvbounds p hp).1,(hvbounds p hp).2,?_,?_,hinactive⟩
  all_goals
    by_cases he : p.1 = p.2
    · have ep : p = (p.1,p.1) := Prod.ext rfl he.symm
      have hz : r p = 0 := by rw [ep]; exact hc _ (hpast p hp ⟨le_rfl,le_rfl,hR.2.2.1⟩)
      simp [hz,he]
    · have hlt : p.1 < p.2 := lt_of_le_of_ne hR.2.2.1 he
      have hquot := riaBc_radiusAverage_eq hs.2.1 (hr.of_le (by norm_num)) hlt htri
        (hc _ (hpast p hp ⟨le_rfl,le_rfl,hR.2.2.1⟩))
      rw [hquot] at hlow hupp
      have hl := (le_div_iff₀ (sub_pos.mpr hlt)).mp hlow
      have hh := (div_le_iff₀ (sub_pos.mpr hlt)).mp hupp
      linarith

end CriticalCollapse.Riabc272
