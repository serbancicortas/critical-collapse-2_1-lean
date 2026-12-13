module

public import CriticalCollapse.Proofs.Ria279.P1Jets

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Rij276 LocexRi184

/-- Graph node C2PHI-E, source carrier conversion (C2PHI-I L69–79):
the listed H-Gamma values and H-r radius bound imply the frozen centre
predicate. Positivity and the zero set follow from H-r; the missing
first scalar and lapse jets are proved from the local centre equations.
Thus the node root need not assume a stronger centre-data predicate. -/
theorem c2phiE_sourceCentre {Λ c K uIn C : ℝ}
    (hK : 0 < K) (huIn : uIn < 0) (hP1 : K*|uIn|^(c^2+1) < 1) (hC : 1 ≤ C)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hrr : ∀ p ∈ regionK (c^2) K uIn, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hΓ : ∀ t, (t,t) ∈ regionK (c^2) K uIn →
      r (t,t) = 0 ∧ partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ partialV (regionK (c^2) K uIn) Ω (t,t) = 0 ∧
      φ (t,t) = phiCenterLog c t) :
    HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) Ω r φ := by
  let D := regionK (c^2) K uIn
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hCp : 0 < C := by linarith only [hC]
  have hCn : 0 ≤ C := hCp.le
  have hr0 (p : ℝ × ℝ) (hp : p ∈ D) : 0 ≤ r p := by
    by_contra he
    have hn : r p < 0 := lt_of_not_ge he
    have hX : 0 < (|p.1|/|p.2|)^(c^2) := Real.rpow_pos_of_pos
      (div_pos (abs_pos.mpr ((hD0 hp).1.trans_lt (hD0 hp).2).ne) (abs_pos.mpr (hD0 hp).2.ne)) _
    have hcub := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hn.ne) hn
    have hneg := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hCp hcub) hX
    have hh := (hrr p hp).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hCn)
    nlinarith only [hh,hneg,abs_nonneg (r p-radius p)]
  refine ⟨?_,?_⟩
  · intro p hp
    refine ⟨hr0 p hp,?_⟩
    change r p = 0 ↔ p.1 = p.2
    constructor
    · intro he
      have hh := hrr p hp
      simp only [he,zero_pow (by decide : (2:ℕ) ≠ 0),zero_pow (by decide : (3:ℕ) ≠ 0),
        zero_mul,min_self,mul_zero,zero_sub,abs_neg] at hh
      have hz : radius p = 0 := abs_nonpos_iff.mp hh
      dsimp [radius] at hz
      linarith only [hz]
    · intro he
      have ep : p = (p.1,p.1) := Prod.ext rfl he.symm
      rw [ep]
      exact (hΓ p.1 (ep ▸ hp)).1
  · rintro ⟨t,v⟩ hp he
    dsimp only at he
    subst v
    have ht : t ∈ Ico uIn 0 := ⟨hp.1,hp.2.1⟩
    obtain ⟨b,h,htb,hb,hh,htube⟩ := regionI_centreTube (sq_nonneg c) hK huIn hP1 ht
    have hd (s : ℝ) (hsI : s ∈ Icc t b) : (s,s) ∈ D := by
      simpa using htube s hsI 0 ⟨le_rfl,hh.le⟩
    let R := centreOfSolution hs htb hb hh htube
      (fun s hsI => (hΓ s (hd s hsI)).1) (fun s hsI => (hΓ s (hd s hsI)).2.1)
    have hj := riaJet_garfinkleDifferenceWithin R c hD0
      (fun s hsI => (hΓ s (hd s hsI)).2.2.2.2) hs.2.2.2.2.2.1
      (fun s hsI => (hΓ s (hd s hsI)).2.2.1)
      (fun p hpD => (hs.2.2.2.2.2.2 p hpD).2.2.2.2) (s := t) ⟨le_rfl,htb.le⟩
    let f := fun q => φ q-phi c q
    have e : EqOn (fun q => φ q-garfinklePhi c q) f D := by
      intro q hq
      dsimp only [f]
      rw [GarfProv.phi_eq c (hD0 hq)]
    have hU0 : partialU D f (t,t) = 0 := by
      rw [← GarfProv.eqOn_partialU e hp]
      simpa only [R,centreOfSolution,Function.iterate_succ_apply,Function.iterate_zero_apply] using hj.2.1 1 0 (by omega)
    have hV0 : partialV D f (t,t) = 0 := by
      rw [← GarfProv.eqOn_partialV e hp]
      simpa only [R,centreOfSolution,Function.iterate_succ_apply,Function.iterate_zero_apply] using hj.2.1 0 1 (by omega)
    have hg : ContDiffOn ℝ 2 (phi c) D0 := (garfExact_smooth c).2.of_le (by norm_num)
    have dg := (hg.mono hD0).differentiableOn (by norm_num) (t,t) hp
    have df := hs.2.2.2.2.1.differentiableOn (by norm_num) (t,t) hp
    have eu := partialU_sub (hs.2.1 _ hp) df dg
    have ev := partialV_sub (hs.2.1 _ hp) df dg
    change partialU D f (t,t) = _ at eu
    change partialV D f (t,t) = _ at ev
    rw [hU0] at eu
    rw [hV0] at ev
    have egU := Model2.partialU_subset hD0 hs.2.1 hp (hg.differentiableOn (by norm_num) _ (hD0 hp))
    have egV := Model2.partialV_subset hD0 hs.2.1 hp (hg.differentiableOn (by norm_num) _ (hD0 hp))
    have ec := (GarfProv.explicit_center c).2 (t,t) (hD0 hp) rfl
    have eGU := GarfProv.eqOn_partialU (GarfProv.phi_eq c) (hD0 hp)
    have eGV := GarfProv.eqOn_partialV (GarfProv.phi_eq c) (hD0 hp)
    have hdu : partialU D φ (t,t) = deriv (phiCenterLog c) t/2 := by
      rw [show partialU D φ (t,t) = partialU D (phi c) (t,t) by linarith only [eu],egU]
      exact ec.2.2.1
    have hdv : partialV D φ (t,t) = deriv (phiCenterLog c) t/2 := by
      rw [show partialV D φ (t,t) = partialV D (phi c) (t,t) by linarith only [ev],egV]
      exact ec.2.2.2.1
    have hdg : UniqueDiffWithinAt ℝ {s : ℝ | ((s,s) : ℝ × ℝ) ∈ D} t :=
      (uniqueDiffOn_Icc htb t ⟨le_rfl,htb.le⟩).mono hd
    have htan := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal (c := 1)
      (hs.2.2.1.differentiableOn (by norm_num) _ hp)
      (fun s hsD => (hΓ s hsD).2.2.1) hdg (hs.2.1 _ hp) hp
    have hΩU : partialU D Ω (t,t) = 0 := by linarith only [htan,(hΓ t hp).2.2.2.1]
    exact ⟨(hΓ t hp).2.1,(hΓ t hp).2.2.2.2,hdu,hdv,(hΓ t hp).2.2.1,hΩU,(hΓ t hp).2.2.2.1⟩

end CriticalCollapse.Ria279
