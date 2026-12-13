module

public import CriticalCollapse.Proofs.RiEps.GeometricScales
public import CriticalCollapse.Proofs.RiEps.RadiusFourthSource
public import CriticalCollapse.Proofs.RiEps.RegisteredCone
public import CriticalCollapse.Proofs.Ria279.UniformEstimatesSeven
public import CriticalCollapse.Proofs.GarfEight.LapseDerivatives

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull GarfExact Ri211 Riabc272 Rij276

/-- RIE-HU, pure outgoing completion: the fourth outgoing radius
estimate holds throughout the background strip from the
registered Region I estimates and the twice-commuted Raychaudhuri equation. -/
theorem background_pureVRadius_registered {n : ℕ} {L c K : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (hparam : (c^2,K) ∈ campaignParameters n L) :
    ∃ U0 ∈ Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ uIn < (0:ℝ), |uIn| ≤ U0 → ∀ O r f : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 L (regionK (c^2) K uIn) O r f →
      HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) O r f →
      let D := regionK (c^2) K uIn
      ∀ p ∈ D, |partialV D (partialV D (partialV D (partialV D r))) p| ≤ C/|p.2|^3 := by
  obtain ⟨hc,hc1,hK⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hL).2 hparam
  have hgap : 0 < 2-c^2*(c^2+1) := by
    nlinarith only [mul_pos (sub_pos.mpr hc1) (show 0 < c^2+2 by positivity)]
  obtain ⟨M,hM,HM⟩ := regionK_uniform_productScales (c^2) K (sq_nonneg c) hc1.le hgap hK
  obtain ⟨_,_,A,hA,U,hU,hU1,H⟩ := Ria279.rr63aU_estimates7 hn hL
  let B := 2+A+A*M
  have hB : 0 < B := by dsimp [B]; positivity
  have hBA : A ≤ B := by dsimp [B]; linarith only [mul_nonneg hA.le hM.le]
  have hBAM : A*M+1 ≤ B := by dsimp [B]; linarith only [hA]
  have hBA2 : A+2 ≤ B := by dsimp [B]; linarith only [mul_nonneg hA.le hM.le]
  refine ⟨U,⟨hU,hU1⟩,B+11*B^2+B^3,by positivity,?_⟩
  intro uIn huIn hcut O r f hs hd D p hp
  have hs2 := LocRi191.gtContU_solution_two hs
  obtain ⟨_,_,H2,H3,H4,_⟩ := H c K uIn hparam huIn hcut O r f hs2 hd
  have hsub : D ⊆ D0 := regionK_subset_D0 hK
  have hpu := hp.2.1
  have hpv := (hsub hp).2
  let u := |p.1|
  let v := |p.2|
  let X := u/v
  let w := u^(-(1:ℝ)/2)*v^(-(1:ℝ)/2)
  have hu : 0 < u := abs_pos.mpr hpu.ne
  have hv : 0 < v := abs_pos.mpr hpv.ne
  have hvu : v ≤ u := by dsimp [u,v]; rw [abs_of_neg hpv,abs_of_neg hpu]; exact neg_le_neg hp.2.2.1
  have hu1 : u ≤ 1 := by
    dsimp only [u]
    rw [abs_of_neg hpu]
    have hh : -uIn ≤ 1 := by rw [← abs_of_neg huIn]; exact hcut.trans hU1
    linarith only [hh,hp.1]
  have hX : 1 ≤ X := (one_le_div hv).2 hvu
  have hX0 := zero_lt_one.trans_le hX
  have hr0 := (hd.1 p hp).1
  have hgeom := (H2.1 p hp).1
  have hrU : r p ≤ u := by
    dsimp [u]; rw [abs_of_neg hpu]
    have hh := hgeom.2.2.2.2.2.1
    linarith only [hh,hpu,hpv]
  have hr1 : |partialV D r p| ≤ 1 := by
    rw [abs_of_nonneg (by linarith only [hgeom.1])]
    exact hgeom.2.1.trans (by norm_num)
  obtain ⟨hg1,_,_,hg2,_⟩ := HM hp hu1 hr0 hrU
  rw [abs_div] at hg1
  change u^2*X^(c^2) ≤ M at hg1
  rw [abs_div] at hg2
  have hw0 : 0 ≤ w := by dsimp [w]; positivity
  have hwu : 1/u ≤ w := by
    have ht := Real.rpow_le_rpow_of_nonpos hv hvu (by norm_num : (-(1:ℝ)/2) ≤ 0)
    calc
      _ = u^(-(1:ℝ)/2)*u^(-(1:ℝ)/2) := by rw [← Real.rpow_add hu]; norm_num [Real.rpow_neg_one,one_div]
      _ ≤ w := by dsimp [w]; gcongr
  have hscale (a : ℝ) (k : ℕ) :
      u^a*v^(-a-(k:ℝ)) = X^a/v^k := by
    dsimp [X]
    rw [Real.div_rpow hu.le hv.le,show -a-(k:ℝ) = -a + -(k:ℝ) by ring,
      Real.rpow_add hv,Real.rpow_neg hv.le a,Real.rpow_neg hv.le (k:ℝ),Real.rpow_natCast]
    ring
  have hScaleV (k : ℕ) : u^(-(1:ℝ)/2)*v^(-(1:ℝ)/2-(k:ℝ)) = w/v^k := by
    rw [sub_eq_add_neg,Real.rpow_add hv,Real.rpow_neg hv.le (k:ℝ),Real.rpow_natCast]
    dsimp [w]
    ring
  have hRadius2 : |partialV D (partialV D r) p| ≤ B/v := by
    have hb := (H2.2.1 p hp).2.2.2.2
    calc
      _ ≤ A*r p*X^(c^2+1) := hb
      _ = A*(r p*u*X^(c^2))/v := by rw [Real.rpow_add hX0,Real.rpow_one]; dsimp [X]; ring
      _ ≤ (A*M)/v := by gcongr
      _ ≤ _ := by gcongr; linarith only [hBAM]
  have hRadius3 : |partialV D (partialV D (partialV D r)) p| ≤ B/v^2 := by
    have hb := (H3 p hp).2.2.2.2.2.2.1
    have heq := (anomalyWeight_identities (s := c^2) hu hv).2.2 2
    norm_num only [Nat.cast_ofNat] at heq
    rw [mul_assoc,heq,(anomalyWeight_identities (s := c^2) hu hv).1] at hb
    apply hb.trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hg1 hA.le).trans (by linarith only [hBAM])) (by positivity)
  have hf1 : |partialV D f p| ≤ B*w := by
    have hb := (H2.2.1 p hp).2.1
    rw [abs_mul,Real.mul_rpow hu.le hv.le] at hb
    exact hb.trans (by gcongr)
  let g := GarfExact.phi c
  have hcabs : |c| ≤ 1 := by nlinarith only [sq_abs c,abs_nonneg c,hc1]
  have hg : ContDiffOn ℝ 3 g D0 := (garfExact_smooth c).2.of_le (by simp)
  have hf := hs.2.2.2.2.1
  have hg1c := contDiffOn_partialV (n := 2) hg garfExact_uniqueDiff
  have hg2c := contDiffOn_partialV (n := 1) hg1c garfExact_uniqueDiff
  have e1 : EqOn (partialV D g) (partialV D0 g) D := fun q hq =>
    Model2.partialV_subset hsub hs.2.1 hq (hg.differentiableOn (by norm_num) q (hsub hq))
  have e2 : EqOn (partialV D (partialV D g)) (partialV D0 (partialV D0 g)) D := by
    intro q hq
    rw [partialV_congr e1 hq]
    exact Model2.partialV_subset hsub hs.2.1 hq (hg1c.differentiableOn (by norm_num) q (hsub hq))
  have e3 : partialV D (partialV D (partialV D g)) p = partialV D0 (partialV D0 (partialV D0 g)) p := by
    rw [partialV_congr e2 hp]
    exact Model2.partialV_subset hsub hs.2.1 hp (hg2c.differentiableOn (by norm_num) p (hsub hp))
  have err2 := (H2.2.2.1 p hp).2.2.1
  have err3 := H4.2.1 p hp
  have eg2 := (GarfEight.garfEight_sourceBounds c hcabs (hsub hp)).2.2.2.1
  have eg3 := (GarfEight.garfEight_sourceBounds c hcabs (hsub hp)).2.2.2.2.2.1
  rw [Ria279.ribLapse2_second_sub hs.2.1 (hf.of_le (by norm_num)) ((hg.mono hsub).of_le (by norm_num)) hp,
    e2 hp] at err2
  rw [Ria279.ribC3lapse_third_sub hs.2.1 hf (hg.mono hsub) hp,e3] at err3
  have hErr2 : A*r p*u^(c^2)*v^(-c^2-1) ≤ A*M*w/v := by
    have heq : u^(c^2)*v^(-c^2-1) = X^(c^2)/v := by simpa using hscale (c^2) 1
    rw [mul_assoc (A*r p),heq]
    calc
      _ = A*(r p*u*X^(c^2))*(1/u)/v := by field_simp
      _ ≤ _ := by gcongr
  have hErr3 : A*u^(c^2+1)*v^(-c^2-2) ≤ A*M*w/v^2 := by
    rw [Real.rpow_add hu,Real.rpow_one]
    have heq : u^(c^2)*v^(-c^2-2) = X^(c^2)/v^2 := by simpa using hscale (c^2) 2
    calc
      _ = A*(u^2*X^(c^2))*(1/u)/v^2 := by
        rw [show A*(u^(c^2)*u)*v^(-c^2-2) = A*u*(u^(c^2)*v^(-c^2-2)) by ring,heq]
        field_simp
      _ ≤ _ := by gcongr
  have addBack {a b A0 B0 : ℝ} (ha : |a-b| ≤ A0) (hb : |b| ≤ B0) :
      |a| ≤ A0+B0 := by
    have h := (abs_add_le (a-b) b).trans (add_le_add ha hb)
    rwa [sub_add_cancel] at h
  have hf2 : |partialV D (partialV D f) p| ≤ B*w/v := by
    have hh : |partialV D0 (partialV D0 g) p| ≤ w/v := by
      exact eg2.trans_eq (by convert hScaleV 1 using 1 <;> norm_num [u,v])
    calc
      _ ≤ A*M*w/v+w/v := addBack (err2.trans hErr2) hh
      _ = (A*M+1)*w/v := by ring
      _ ≤ _ := by gcongr
  have hf3 : |partialV D (partialV D (partialV D f)) p| ≤ B*w/v^2 := by
    have hh : |partialV D0 (partialV D0 (partialV D0 g)) p| ≤ w/v^2 := by
      exact eg3.trans_eq (by
        convert hScaleV 2 using 1
        norm_num [u,v])
    calc
      _ ≤ A*M*w/v^2+w/v^2 := addBack (err3.trans hErr3) hh
      _ = (A*M+1)*w/v^2 := by ring
      _ ≤ _ := by gcongr
  let l := fun q => Real.log (O q)
  let b := fun q => Real.log (lapse c q)
  have hb : ContDiffOn ℝ 3 b D0 := by
    have hh := garfExact_solution c 3 (by norm_num)
    exact hh.2.2.1.log (fun q hq => (hh.2.2.2.2.2.1 q hq).ne')
  have hb1 := contDiffOn_partialV (n := 2) hb garfExact_uniqueDiff
  have hb2 := contDiffOn_partialV (n := 1) hb1 garfExact_uniqueDiff
  have e1b : EqOn (partialV D b) (partialV D0 b) D := fun q hq =>
    Model2.partialV_subset hsub hs.2.1 hq (hb.differentiableOn (by norm_num) q (hsub hq))
  have e2b : EqOn (partialV D (partialV D b)) (partialV D0 (partialV D0 b)) D := by
    intro q hq
    rw [partialV_congr e1b hq]
    exact Model2.partialV_subset hsub hs.2.1 hq (hb1.differentiableOn (by norm_num) q (hsub hq))
  have e3b : partialV D (partialV D (partialV D b)) p =
      partialV D0 (partialV D0 (partialV D0 b)) p := by
    rw [partialV_congr e2b hp]
    exact Model2.partialV_subset hsub hs.2.1 hp (hb2.differentiableOn (by norm_num) p (hsub hp))
  have hL1 : |partialV D l p| ≤ B/v := ((H2.2.1 p hp).2.2.1).trans (by gcongr)
  have hL2 : |partialV D (partialV D l) p| ≤ B/v^2 := ((H3 p hp).2.2.2.1).trans (by gcongr)
  have hLdiff := H4.2.2.2.2.2.2.1 p hp
  change |partialV D (partialV D (partialV D l)) p-partialV D (partialV D (partialV D b)) p| ≤ _ at hLdiff
  rw [e3b,mul_assoc] at hLdiff
  have hBulk : u^(c^2+1)*v^(-c^2-2) ≤ 1/v^3 := by
    have hh : u^(c^2+1)*v^(-c^2-2) = X^(c^2+1)/v := by
      have H := hscale (c^2+1) 1
      norm_num only [Nat.cast_one,pow_one] at H
      rw [show -(c^2+1)-1 = -c^2-2 by ring] at H
      exact H
    rw [hh]
    calc
      _ ≤ X^(2:ℝ)/v := div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hX (by linarith only [hc1])) hv.le
      _ ≤ (1/v)^2/v := by rw [Real.rpow_two]; dsimp [X]; gcongr
      _ = _ := by ring
  have hG3 : |partialV D0 (partialV D0 (partialV D0 b)) p| ≤ 2/v^3 := by
    apply (GarfEight.garfEight_lapseThird c (hsub hp)).trans
    change 2*c^2*v^(-3:ℝ) ≤ _
    rw [Real.rpow_neg hv.le,Real.rpow_ofNat,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith only [hc1]) (by positivity)
  have hL3 : |partialV D (partialV D (partialV D l)) p| ≤ B/v^3 := by
    calc
      _ ≤ A*(1/v^3)+2/v^3 := addBack (hLdiff.trans (mul_le_mul_of_nonneg_left hBulk hA.le)) hG3
      _ = (A+2)/v^3 := by ring
      _ ≤ _ := by gcongr
  exact radiusFourthV_of_solution hs hp hB.le hu hv hvu hr0 hrU hr1
    hRadius2 hRadius3 hf1 hf2 hf3 hL1 hL2 hL3

/-- RIE-HU, background pure outgoing completion: the coefficient
and cone cutoff for the enlarged background depend only on n and
the cosmological constant, uniformly for both signs of c. -/
theorem background_pureVRadius_campaign {n : ℕ} {Lambda : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0) :
    ∃ U0 ∈ Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      ∀ uIn < (0 : ℝ), |uIn| ≤ U0 → ∀ O r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Lambda
        (regionK (c^2) ((4 : ℝ)^(zC c-1)*|Lambda|^(1/c^2)) uIn) O r phi →
      HasCenterData (regionK (c^2) ((4 : ℝ)^(zC c-1)*|Lambda|^(1/c^2)) uIn)
        (phiCenterLog c) O r phi →
      let D := regionK (c^2) ((4 : ℝ)^(zC c-1)*|Lambda|^(1/c^2)) uIn
      ∀ p ∈ D,
      |partialV D (partialV D (partialV D (partialV D r))) p| ≤ C/|p.2|^3 := by
  let q : ℝ := (2*(n : ℝ)-1)/(2*(n : ℝ))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := div_pos (by linarith only [hn4]) (by positivity)
  let c0 := Real.sqrt q
  have hc0 : c0^2 = q := Real.sq_sqrt hq.le
  have hparam (d : ℝ) (hd : d^2 = q) :
      (d^2,(4 : ℝ)^(zC d-1)*|Lambda|^(1/d^2)) ∈ campaignParameters n Lambda := by
    have hdeq : d^2 = 1-1/(2*(n : ℝ)) := by rw [hd]; dsimp [q]; field_simp [hn0.ne']
    have hdl : (3/4 : ℝ) ≤ d^2 := by
      rw [hd]
      apply (le_div_iff₀ (by positivity : 0 < 2*(n : ℝ))).2
      nlinarith only [hn4]
    have hdpos : 0 < d^2 := by linarith only [hdl]
    refine ⟨(d^2,zC d-1),⟨⟨hdl,hdeq.le⟩,?_,?_⟩,rfl⟩
    · unfold zC
      have hi : 1/(2*d^2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [hdl])
      linarith only [hi]
    · unfold zC
      have hi : 0 ≤ 1/(2*d^2) := by positivity
      linarith only [hi]
  obtain ⟨Up,hUp,Cp,hCp,Hp⟩ := background_pureVRadius_registered hn hLambda (hparam c0 hc0)
  obtain ⟨Um,hUm,Cm,hCm,Hm⟩ := background_pureVRadius_registered hn hLambda
    (hparam (-c0) (by simpa only [neg_sq] using hc0))
  let U0 := min Up Um
  let C := max Cp Cm
  refine ⟨U0,⟨lt_min hUp.1 hUm.1,(min_le_left _ _).trans hUp.2⟩,
    C,hCp.trans_le (le_max_left _ _),?_⟩
  intro c hc uIn huIn hcut O r phi hs hd D p hp
  have hcase : c = c0 ∨ c = -c0 := by
    change c^2 = q at hc
    have hh : (c-c0)*(c+c0) = 0 := by nlinarith only [hc,hc0]
    rcases mul_eq_zero.mp hh with hh | hh
    · left; linarith only [hh]
    · right; linarith only [hh]
  rcases hcase with hh | hh
  · subst c
    have H := Hp uIn huIn (hcut.trans (min_le_left _ _)) O r phi hs hd p hp
    exact H.trans (by dsimp [C]; gcongr; exact le_max_left _ _)
  · subst c
    have H := Hm uIn huIn (hcut.trans (min_le_right _ _)) O r phi hs hd p hp
    exact H.trans (by dsimp [C]; gcongr; exact le_max_right _ _)

end CriticalCollapse.RiEps
