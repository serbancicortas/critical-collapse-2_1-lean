module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiBoot

open Set
open scoped ENNReal

/-- Graph node RIE-TL: continuity cancels the
interface term; a function decreasing on either side decreases across the seam. -/
theorem rieTL_antitoneAcross {a b s : ℝ} {f : ℝ → ℝ}
    (hs : s ∈ Icc a b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ≠ s → DifferentiableAt ℝ f t)
    (hle : ∀ t ∈ Ioo a b, t ≠ s → deriv f t ≤ 0) :
    AntitoneOn f (Icc a b) := by
  have hleft : AntitoneOn f (Icc a s) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (hf.mono (Icc_subset_Icc le_rfl hs.2))
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t ⟨ht.1, lt_of_lt_of_le ht.2 hs.2⟩ (ne_of_lt ht.2)).differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact hle t ⟨ht.1, lt_of_lt_of_le ht.2 hs.2⟩ (ne_of_lt ht.2)
  have hright : AntitoneOn f (Icc s b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (hf.mono (Icc_subset_Icc hs.1 le_rfl))
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t ⟨lt_of_le_of_lt hs.1 ht.1, ht.2⟩ (ne_of_gt ht.1)).differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact hle t ⟨lt_of_le_of_lt hs.1 ht.1, ht.2⟩ (ne_of_gt ht.1)
  intro x hx y hy hxy
  by_cases hyS : y ≤ s
  · exact hleft ⟨hx.1, hxy.trans hyS⟩ ⟨hy.1, hyS⟩ hxy
  by_cases hxS : s ≤ x
  · exact hright ⟨hxS,hx.2⟩ ⟨hxS.trans hxy,hy.2⟩ hxy
  exact (hright ⟨le_rfl,hs.2⟩ ⟨(le_of_not_ge hyS),hy.2⟩
    (le_of_not_ge hyS)).trans
    (hleft ⟨hx.1,le_of_not_ge hxS⟩ ⟨hs.1,le_rfl⟩ (le_of_not_ge hxS))

/-- Graph node RIE-TL: the integrating factor
rho^(k/2) is legitimate away from the centre, without global smoothness. -/
theorem rieTL_weightDerivative {ρ Y : ℝ → ℝ} {t k C h r d : ℝ}
    (hr : 0 < ρ t) (hρ : HasDerivAt ρ r t) (hY : HasDerivAt Y d t)
    (heq : 2*ρ t*d + k*r*Y t = h) :
    HasDerivAt (fun x => (ρ x)^(k/2)*(Y x-C))
      ((ρ t)^(k/2-1)/2*(h-k*r*C)) t := by
  have hp := (hρ.rpow_const (p := k/2) (Or.inl hr.ne')).mul (hY.sub_const C)
  convert hp using 1
  have hw : (ρ t)^(k/2) = (ρ t)^(k/2-1)*ρ t := by
    rw [← Real.rpow_add_one hr.ne']
    congr 1
    ring
  rw [hw]
  rw [← heq]
  ring

/-- Graph node RIE-TL: the positive
rho derivative and its zero centre value give positivity off the centre. -/
theorem rieTL_rhoPositive {a b : ℝ} {ρ ρv : ℝ → ℝ}
    (hcont : ContinuousOn ρ (Icc a b)) (hzero : ρ a = 0)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt ρ (ρv t) t)
    (hpos : ∀ t ∈ Ioo a b, 0 < ρv t) :
    ∀ t ∈ Ioc a b, 0 < ρ t := by
  have hm : StrictMonoOn ρ (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    intro t ht
    rw [interior_Icc] at ht
    rw [(hd t ht).deriv]
    exact hpos t ht
  intro t ht
  have h := hm ⟨le_rfl,ht.1.le.trans ht.2⟩ ⟨ht.1.le,ht.2⟩ ht.1
  simpa [hzero] using h

/-- Graph node RIE-TL: upper comparison
for a centre transport equation on a segment with one continuous seam. -/
theorem rieTL_upper {a b s k M : ℝ} {ρ ρv Y H : ℝ → ℝ}
    (hab : a < b) (hs : s ∈ Icc a b) (hk : 0 < k) (hM : 0 ≤ M)
    (hρc : ContinuousOn ρ (Icc a b)) (hρ0 : ρ a = 0)
    (hρd : ∀ t ∈ Ioo a b, HasDerivAt ρ (ρv t) t)
    (hρlo : ∀ t ∈ Ioo a b, 1/4 ≤ ρv t)
    (hYc : ContinuousOn Y (Icc a b))
    (hYd : ∀ t ∈ Ioo a b, t ≠ s → DifferentiableAt ℝ Y t)
    (heq : ∀ t ∈ Ioo a b, t ≠ s →
      2*ρ t*deriv Y t+k*ρv t*Y t = H t)
    (hH : ∀ t ∈ Icc a b, H t ≤ M) : Y b ≤ (4/k)*M := by
  let C := (4/k)*M
  let W := fun t => (ρ t)^(k/2)*(Y t-C)
  have hρpos := rieTL_rhoPositive hρc hρ0 hρd
    (fun t ht => lt_of_lt_of_le (by norm_num) (hρlo t ht))
  have hWc : ContinuousOn W (Icc a b) :=
    (hρc.rpow_const (fun _ _ => Or.inr (by positivity))).mul (hYc.sub continuousOn_const)
  have hWd : ∀ t ∈ Ioo a b, t ≠ s →
      HasDerivAt W ((ρ t)^(k/2-1)/2*(H t-k*ρv t*C)) t := by
    intro t ht hts
    exact rieTL_weightDerivative (hρpos t ⟨ht.1,ht.2.le⟩) (hρd t ht)
      (hYd t ht hts).hasDerivAt (heq t ht hts)
  have hWmono : AntitoneOn W (Icc a b) := by
    apply rieTL_antitoneAcross hs hWc
      (fun t ht hts => (hWd t ht hts).differentiableAt)
    intro t ht hts
    rw [(hWd t ht hts).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (Real.rpow_nonneg (hρpos t ⟨ht.1,ht.2.le⟩).le _) (by norm_num))
    have hcoeff : k*ρv t*C = 4*ρv t*M := by dsimp [C]; field_simp
    rw [hcoeff]
    have hh := hH t ⟨ht.1.le,ht.2.le⟩
    have hlo := mul_le_mul_of_nonneg_right (hρlo t ht) hM
    nlinarith
  have hW : W b ≤ 0 := by
    have h := hWmono ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab.le
    simpa [W,hρ0,Real.zero_rpow (show k/2 ≠ 0 by positivity)] using h
  have hpow : 0 < (ρ b)^(k/2) := Real.rpow_pos_of_pos (hρpos b ⟨hab,le_rfl⟩) _
  have : Y b-C ≤ 0 := by
    by_contra hn
    exact (not_lt_of_ge hW) (mul_pos hpow (lt_of_not_ge hn))
  exact sub_nonpos.1 this

/-- Graph node RIE-TL: the universal 4/k
estimate, expressed for every real upper bound of the absolute source. This
form also covers unbounded H without assigning a finite real supremum. -/
theorem rieTL_bound {a b s k M : ℝ} {ρ ρv Y H : ℝ → ℝ}
    (hab : a < b) (hs : s ∈ Icc a b) (hk : k = 1 ∨ k = 3)
    (hρc : ContinuousOn ρ (Icc a b)) (hρ0 : ρ a = 0)
    (hρd : ∀ t ∈ Ioo a b, HasDerivAt ρ (ρv t) t)
    (hρlo : ∀ t ∈ Ioo a b, 1/4 ≤ ρv t)
    (hYc : ContinuousOn Y (Icc a b))
    (hYd : ∀ t ∈ Ioo a b, t ≠ s → DifferentiableAt ℝ Y t)
    (heq : ∀ t ∈ Ioo a b, t ≠ s →
      2*ρ t*deriv Y t+k*ρv t*Y t = H t)
    (hH : ∀ t ∈ Icc a b, |H t| ≤ M) : |Y b| ≤ (4/k)*M := by
  have hkpos : 0 < k := by rcases hk with rfl | rfl <;> norm_num
  have hM : 0 ≤ M := (abs_nonneg (H a)).trans (hH a ⟨le_rfl,hab.le⟩)
  apply abs_le.2
  constructor
  · have heq' : ∀ t ∈ Ioo a b, t ≠ s →
        2*ρ t*deriv (fun x => -Y x) t+k*ρv t*(-Y t) = -H t := by
      intro t ht hts
      change 2*ρ t*deriv (-Y) t+k*ρv t*(-Y t) = -H t
      rw [(hYd t ht hts).hasDerivAt.neg.deriv]
      linarith [heq t ht hts]
    have h := rieTL_upper hab hs hkpos hM hρc hρ0 hρd hρlo hYc.neg
      (fun t ht hts => (hYd t ht hts).neg) heq'
      (fun t ht => (neg_le_abs (H t)).trans (hH t ht))
    simp only [Pi.neg_apply] at h
    linarith
  · exact rieTL_upper hab hs hkpos hM hρc hρ0 hρd hρlo hYc hYd heq
      (fun t ht => (le_abs_self (H t)).trans (hH t ht))

/--: the supremum of the absolute transport source,
allowed to be infinite when H has an unbounded one-sided seam derivative. -/
noncomputable def transportSourceSup (H : ℝ → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ t : Icc a b, ENNReal.ofReal |H t|

/-- Graph node RIE-TL: the reviewed piecewise
transport bound with the exact universal constant 4/k and the full supremum.
Only interior differentiability is used, weaker than the source's domain C1. -/
theorem rieTL {a b s k : ℝ} {ρ ρv Y H : ℝ → ℝ}
    (hab : a < b) (hs : s ∈ Icc a b) (hk : k = 1 ∨ k = 3)
    (hρc : ContinuousOn ρ (Icc a b)) (hρ0 : ρ a = 0)
    (hρd : ∀ t ∈ Ioo a b, HasDerivAt ρ (ρv t) t)
    (hρlo : ∀ t ∈ Ioo a b, 1/4 ≤ ρv t)
    (hYc : ContinuousOn Y (Icc a b))
    (hYd : ∀ t ∈ Ioo a b, t ≠ s → DifferentiableAt ℝ Y t)
    (heq : ∀ t ∈ Ioo a b, t ≠ s →
      2*ρ t*deriv Y t+k*ρv t*Y t = H t) :
    ENNReal.ofReal |Y b| ≤ ENNReal.ofReal (4/k)*transportSourceSup H a b := by
  have hkpos : 0 < k := by rcases hk with rfl | rfl <;> norm_num
  by_cases htop : transportSourceSup H a b = ⊤
  · rw [htop,ENNReal.mul_top (by simpa using (show ¬4/k ≤ (0:ℝ) from not_le.mpr (div_pos (by norm_num) hkpos)))]
    exact le_top
  have hH : ∀ t ∈ Icc a b, |H t| ≤ (transportSourceSup H a b).toReal := by
    intro t ht
    have h := ENNReal.toReal_mono htop
      (le_iSup (fun x : Icc a b => ENNReal.ofReal |H x|) ⟨t,ht⟩)
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using h
  have h := ENNReal.ofReal_le_ofReal
    (rieTL_bound hab hs hk hρc hρ0 hρd hρlo hYc hYd heq hH)
  rwa [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal htop] at h

/--: the source C1 radius on its closed centre
segment and the continuous scalar that is C1 off one possible seam. -/
def CentreTransportData (a b s k : ℝ) (ρ Y H : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 ρ (Icc a b) ∧ ρ a = 0 ∧
  (∀ t ∈ Icc a b, derivWithin ρ (Icc a b) t ∈ Icc (1/4) (3/4)) ∧
  ContinuousOn Y (Icc a b) ∧ ContDiffOn ℝ 1 Y (Ioo a b \ {s}) ∧
  ∀ t ∈ Ioo a b \ {s},
    2*ρ t*derivWithin Y (Ioo a b \ {s}) t +
      k*derivWithin ρ (Icc a b) t*Y t = H t

/-- Graph node RIE-TL: the reviewed
transport lemma with domain C1 premises and within-domain derivatives. -/
theorem rieTL_of_contDiffOn {a b s k : ℝ} {ρ Y H : ℝ → ℝ}
    (hs : s ∈ Icc a b) (hk : k = 1 ∨ k = 3)
    (h : CentreTransportData a b s k ρ Y H) :
    ENNReal.ofReal |Y b| ≤ ENNReal.ofReal (4/k)*transportSourceSup H a b := by
  obtain ⟨hρc,hρ0,hρb,hYc,hYd,heq⟩ := h
  have hab : a < b := by
    have hle : a ≤ b := hs.1.trans hs.2
    by_contra hlt
    have he : b = a := le_antisymm (le_of_not_gt hlt) hle
    subst b
    have hc : EqOn ρ (fun _ => ρ a) (Icc a a) := by
      intro t ht
      have : t = a := le_antisymm ht.2 ht.1
      simp [this]
    have hd0 : derivWithin ρ (Icc a a) a = 0 := by
      rw [derivWithin_congr hc rfl]
      exact congrFun (derivWithin_const (Icc a a) (ρ a)) a
    have hlo := (hρb a ⟨le_rfl,le_rfl⟩).1
    rw [hd0] at hlo
    norm_num at hlo
  have hρd : ∀ t ∈ Ioo a b,
      HasDerivAt ρ (derivWithin ρ (Icc a b) t) t := by
    intro t ht
    exact ((hρc.differentiableOn (by norm_num)) t ⟨ht.1.le,ht.2.le⟩).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have ho : IsOpen (Ioo a b \ {s}) := isOpen_Ioo.sdiff isClosed_singleton
  have hYat : ∀ t ∈ Ioo a b, t ≠ s → DifferentiableAt ℝ Y t := by
    intro t ht hts
    exact ((hYd.differentiableOn (by norm_num)) t ⟨ht,hts⟩).differentiableAt
      (ho.mem_nhds ⟨ht,hts⟩)
  apply rieTL hab hs hk hρc.continuousOn hρ0 hρd
    (fun t ht => (hρb t ⟨ht.1.le,ht.2.le⟩).1) hYc hYat
  intro t ht hts
  have he := heq t ⟨ht,hts⟩
  rw [derivWithin_of_mem_nhds (ho.mem_nhds ⟨ht,hts⟩)] at he
  exact he

end CriticalCollapse.RiBoot
