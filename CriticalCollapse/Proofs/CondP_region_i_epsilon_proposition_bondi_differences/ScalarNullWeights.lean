module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.ScalarRadialWeights

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull

/-- Transfer the three Garfinkle incoming scalar weights to the perturbed
scalar on the source. The mixed estimates also apply at the centre. -/
theorem scalar_null_source_weights {D : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} {c r A M : ℝ}
    (hD : UniqueDiffOn ℝ D) (hDom : D ⊆ GarfExact.D0) (hp : p ∈ D)
    (hφ : ContDiffOn ℝ 3 φ D) (hc : |c| ≤ 1) (hM : 1 ≤ M) (hA : 0 ≤ A)
    (hr : 0 ≤ r) (hrU : r ≤ M*|p.1|)
    (hScale : |p.1|^2 * |p.1/p.2|^(c^2) ≤ A)
    (h₀ : |partialU D (fun q => φ q-garfinklePhi c q) p| ≤
      M*(r*|p.1|^(c^2-1/2)*|p.2|^(-c^2+1/2)))
    (h₁ : |partialU D (partialV D (fun q => φ q-garfinklePhi c q)) p| ≤
      M*(r*|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)))
    (h₂ : |partialU D (partialV D (partialV D (fun q => φ q-garfinklePhi c q))) p| ≤
      M*(|p.1|^(c^2)*|p.2|^(-c^2-1))) :
    let u := |p.1|
    let v := |p.2|
    let W := Real.sqrt u * Real.sqrt v
    let K := 1+M^2*A
    |partialU D φ p| ≤ K/u ∧
    |partialU D (partialV D φ) p| ≤ K/(u*W) ∧
    |partialU D (partialV D (partialV D φ)) p| ≤ K/(u*W*v) := by
  intro u v W K
  have hpG := hDom hp
  have hu : 0 < u := abs_pos.mpr (hpG.1.trans_lt hpG.2).ne
  have hv : 0 < v := abs_pos.mpr hpG.2.ne
  have hvu : v ≤ u := by
    dsimp only [u,v]
    rw [abs_of_neg hpG.2, abs_of_neg (hpG.1.trans_lt hpG.2)]
    exact neg_le_neg hpG.1
  have hW : 0 < W := mul_pos (Real.sqrt_pos.mpr hu) (Real.sqrt_pos.mpr hv)
  have hW2 : W^2 = u*v := by dsimp only [W]; rw [mul_pow, Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]
  have hWv : v ≤ W := by
    calc
      v = Real.sqrt v*Real.sqrt v := by rw [← pow_two, Real.sq_sqrt hv.le]
      _ ≤ W := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hvu) (Real.sqrt_nonneg _)
  have hWu : W ≤ u := by
    calc
      W ≤ Real.sqrt u*Real.sqrt u := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvu) (Real.sqrt_nonneg _)
      _ = u := by rw [← pow_two, Real.sq_sqrt hu.le]
  let X := |p.1/p.2|^(c^2)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hEqX : X = u^(c^2)/v^(c^2) := by
    dsimp only [X]
    rw [abs_div, Real.div_rpow hu.le hv.le]
  have hScale' : u^2*X ≤ A := hScale
  have hZ : u^(c^2-1/2)*v^(-c^2-1/2) = X/W := by
    rw [hEqX, Real.rpow_sub hu, show -c^2-1/2 = -(c^2+1/2) by ring,
      Real.rpow_neg hv.le, Real.rpow_add hv, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    dsimp [W]
    ring
  have hZ₀ : u^(c^2-1/2)*v^(-c^2+1/2) = (X/W)*v := by
    rw [← hZ, show -c^2+1/2 = (-c^2-1/2)+1 by ring, Real.rpow_add hv, Real.rpow_one]
    ring
  have hZ₂ : u^(c^2)*v^(-c^2-1) = X/v := by
    rw [hEqX, show -c^2-1 = -(c^2+1) by ring, Real.rpow_neg hv.le,
      Real.rpow_add hv, Real.rpow_one]
    ring
  have hM₀ : 0 ≤ M := by linarith
  have hMr : r*u*X ≤ M*A := calc
    _ ≤ (M*u)*u*X := by gcongr
    _ = M*(u^2*X) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hScale' hM₀
  have hM₂ : M ≤ M^2 := by nlinarith only [mul_nonneg hM₀ (sub_nonneg.mpr hM)]
  have hE₀ : r*(X/W)*v ≤ M*A/u := by
    have hvW : v/W ≤ 1 := (div_le_one hW).mpr hWv
    calc
      _ = r*X*(v/W) := by ring
      _ ≤ r*X := mul_le_of_le_one_right (mul_nonneg hr hX) hvW
      _ ≤ _ := (le_div_iff₀ hu).mpr (by linarith only [hMr])
  have hE₁ : r*(X/W) ≤ M*A/(u*W) := by
    apply (le_div_iff₀ (mul_pos hu hW)).mpr
    convert hMr using 1
    field_simp
  have hE₂ : X/v ≤ A/(u*W*v) := by
    apply (le_div_iff₀ (mul_pos (mul_pos hu hW) hv)).mpr
    have hh : X*(u*W) ≤ A := calc
      _ ≤ X*(u*u) := by gcongr
      _ = u^2*X := by ring
      _ ≤ A := hScale'
    convert hh using 1
    field_simp
  let G := GarfExact.phi c
  let E := fun q => φ q-garfinklePhi c q
  have hG : ContDiffOn ℝ 3 G GarfExact.D0 := (GarfExact.garfExact_smooth c).2.of_le (by norm_num)
  have hE : ContDiffOn ℝ 3 E D := (hφ.sub (hG.mono hDom)).congr
    (fun q hq => by dsimp [E,G]; rw [GarfProv.phi_eq c (hDom hq)])
  have heq : EqOn φ (fun q => E q+G q) D := by
    intro q hq
    dsimp [E,G]
    rw [GarfProv.phi_eq c (hDom hq), sub_add_cancel]
  have addV (k : ℕ) (hk : k ≤ 2) : EqOn ((partialV D)^[k] φ)
      (fun q => ((partialV D)^[k] E) q + ((partialV GarfExact.D0)^[k] G) q) D := by
    intro q hq
    rw [Calc.iterate_partialV_congr k heq hq,
      Locex173.iterate_partialV_add hD k
        (hE.of_le (by exact_mod_cast (hk.trans (by norm_num : 2 ≤ 3))))
        ((hG.mono hDom).of_le (by exact_mod_cast (hk.trans (by norm_num : 2 ≤ 3)))) hq]
    exact congrArg (((partialV D)^[k] E) q + ·)
      (Ren227.iterate_partialV_subset hDom hD GarfExact.garfExact_uniqueDiff hG
        (hk.trans (by norm_num : 2 ≤ 3)) hq)
  have eu₀ : partialU D φ p = partialU D E p + partialU GarfExact.D0 G p := by
    rw [partialU_congr heq hp, partialU_add (hD p hp)
      (hE.differentiableOn (by norm_num) p hp)
      ((hG.mono hDom).differentiableOn (by norm_num) p hp),
      Model2.partialU_subset hDom hD hp (hG.differentiableOn (by norm_num) p hpG)]
  have dE₁ : ContDiffOn ℝ 2 (partialV D E) D := contDiffOn_partialV hE hD
  have dG₁ : ContDiffOn ℝ 2 (partialV GarfExact.D0 G) GarfExact.D0 :=
    contDiffOn_partialV hG GarfExact.garfExact_uniqueDiff
  have eu₁ : partialU D (partialV D φ) p =
      partialU D (partialV D E) p + partialU GarfExact.D0 (partialV GarfExact.D0 G) p := by
    have eq : EqOn (partialV D φ) (fun q => partialV D E q + partialV GarfExact.D0 G q) D :=
      addV 1 (by norm_num)
    rw [partialU_congr eq hp, partialU_add (hD p hp)
      (dE₁.differentiableOn (by norm_num) p hp) ((dG₁.mono hDom).differentiableOn (by norm_num) p hp),
      Model2.partialU_subset hDom hD hp (dG₁.differentiableOn (by norm_num) p hpG)]
  have dE₂ : ContDiffOn ℝ 1 (partialV D (partialV D E)) D := contDiffOn_partialV dE₁ hD
  have dG₂ : ContDiffOn ℝ 1 (partialV GarfExact.D0 (partialV GarfExact.D0 G)) GarfExact.D0 :=
    contDiffOn_partialV dG₁ GarfExact.garfExact_uniqueDiff
  have eu₂ : partialU D (partialV D (partialV D φ)) p =
      partialU D (partialV D (partialV D E)) p +
        partialU GarfExact.D0 (partialV GarfExact.D0 (partialV GarfExact.D0 G)) p := by
    have eq : EqOn (partialV D (partialV D φ))
        (fun q => partialV D (partialV D E) q + partialV GarfExact.D0 (partialV GarfExact.D0 G) q) D :=
      addV 2 (by norm_num)
    rw [partialU_congr eq hp, partialU_add (hD p hp)
      (dE₂.differentiableOn (by norm_num) p hp) ((dG₂.mono hDom).differentiableOn (by norm_num) p hp),
      Model2.partialU_subset hDom hD hp (dG₂.differentiableOn (by norm_num) p hpG)]
  obtain ⟨g₀,_,g₁,_,g₂,_,_,_⟩ := GarfEight.garfEight_sourceBounds c hc hpG
  have w₀ : u^(-1:ℝ) = 1/u := by rw [Real.rpow_neg_one, one_div]
  have w₁ : u^(-(3:ℝ)/2)*v^(-(1:ℝ)/2) = 1/(u*W) := by
    rw [show -(3:ℝ)/2 = -(1/2)-1 by ring, Real.rpow_sub hu, Real.rpow_one,
      show -(1:ℝ)/2 = -(1/2) by ring, Real.rpow_neg hu.le, Real.rpow_neg hv.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    dsimp [W]
    ring
  have w₂ : |p.1*p.2|^(-(3:ℝ)/2) = 1/(u*W*v) := by
    rw [abs_mul]
    change (u*v)^(-(3:ℝ)/2) = _
    rw [show -(3:ℝ)/2 = -(1/2)-1 by ring, Real.rpow_sub (mul_pos hu hv),
      Real.rpow_one, Real.rpow_neg (mul_pos hu hv).le, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul hu.le]
    dsimp [W]
    ring
  change |partialU D E p| ≤ _ at h₀
  change |partialU D (partialV D E) p| ≤ _ at h₁
  change |partialU D (partialV D (partialV D E)) p| ≤ _ at h₂
  change |partialU GarfExact.D0 G p| ≤ u^(-1:ℝ) at g₀
  change |partialU GarfExact.D0 (partialV GarfExact.D0 G) p| ≤ u^(-(3:ℝ)/2)*v^(-(1:ℝ)/2) at g₁
  change |partialU GarfExact.D0 (partialV GarfExact.D0 (partialV GarfExact.D0 G)) p| ≤ _ at g₂
  change |partialU D E p| ≤ M*(r*u^(c^2-1/2)*v^(-c^2+1/2)) at h₀
  change |partialU D (partialV D E) p| ≤ M*(r*u^(c^2-1/2)*v^(-c^2-1/2)) at h₁
  change |partialU D (partialV D (partialV D E)) p| ≤ M*(u^(c^2)*v^(-c^2-1)) at h₂
  rw [mul_assoc r, hZ₀, ← mul_assoc r] at h₀
  rw [mul_assoc r, hZ] at h₁
  rw [hZ₂] at h₂
  refine ⟨?_,?_,?_⟩
  · rw [eu₀]
    exact (abs_add_le _ _).trans ((add_le_add (h₀.trans (mul_le_mul_of_nonneg_left hE₀ hM₀))
      (g₀.trans_eq w₀)).trans_eq (by dsimp [K]; ring))
  · rw [eu₁]
    exact (abs_add_le _ _).trans ((add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hE₁ hM₀))
      (g₁.trans_eq w₁)).trans_eq (by dsimp [K]; ring))
  · rw [eu₂]
    refine (abs_add_le _ _).trans ((add_le_add (h₂.trans (mul_le_mul_of_nonneg_left hE₂ hM₀))
      (g₂.trans_eq w₂)).trans ?_)
    calc
      _ = (1+M*A)/(u*W*v) := by ring
      _ ≤ K/(u*W*v) := by dsimp [K]; gcongr

/-- Carry the weighted first incoming scalar derivative and its two radial
derivatives through the exact one-null conversion. -/
theorem scalar_null_bondi_weights {u v P R f₀ f₁ f₂ A M : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hP : 1/4 ≤ P) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hR : |R| ≤ A/v)
    (h₀ : |f₀| ≤ M/u) (h₁ : |f₁| ≤ M/(u*(Real.sqrt u*Real.sqrt v)))
    (h₂ : |f₂| ≤ M/(u*(Real.sqrt u*Real.sqrt v)*v)) :
    let X := u/v
    let C := (16+64*A)*M
    |f₀| ≤ C/u ∧ |f₁/P| ≤ C/u^2*X^(1/2:ℝ) ∧
      |f₂/P^2-R*f₁/P^3| ≤ C/u^3*X^(3/2:ℝ) := by
  intro X C
  let W := Real.sqrt u*Real.sqrt v
  have hW : 0 < W := mul_pos (Real.sqrt_pos.mpr hu) (Real.sqrt_pos.mpr hv)
  have hP₀ : 0 < P := by linarith
  have hI : P⁻¹ ≤ 4 := by
    have hh := (inv_le_inv₀ hP₀ (by norm_num : (0:ℝ) < 1/4)).2 hP
    norm_num at hh
    exact hh
  have hI₀ : 0 ≤ P⁻¹ := inv_nonneg.mpr hP₀.le
  have hterm (a : ℝ) (k : ℕ) : |a/P^k| ≤ |a| * (4:ℝ)^k := by
    rw [abs_div, abs_pow, abs_of_pos hP₀, div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hI₀ hI k) (abs_nonneg _)
  have hX : X^(1/2:ℝ) = u/W := by
    dsimp only [X]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div hu.le]
    dsimp [W]
    have hs := (Real.sqrt_pos.mpr hu).ne'
    have ht := (Real.sqrt_pos.mpr hv).ne'
    field_simp
    exact Real.sq_sqrt hu.le
  have hX' : X^(3/2:ℝ) = (u/W)*(u/v) := by
    rw [show (3/2:ℝ) = 1/2+1 by norm_num, Real.rpow_add (div_pos hu hv), hX, Real.rpow_one]
  have hC₄ : 4*M ≤ C := by dsimp [C]; nlinarith only [hM, mul_nonneg hA hM]
  refine ⟨h₀.trans (div_le_div_of_nonneg_right (by linarith only [hC₄,hM]) hu.le), ?_, ?_⟩
  · rw [hX, show C/u^2*(u/W) = C/(u*W) by field_simp]
    calc
      _ ≤ 4*|f₁| := by simpa only [pow_one, mul_comm] using hterm f₁ 1
      _ ≤ 4*(M/(u*W)) := mul_le_mul_of_nonneg_left h₁ (by norm_num)
      _ ≤ _ := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hC₄ (by positivity)
  · rw [hX', show C/u^3*(u/W*(u/v)) = C/(u*W*v) by field_simp]
    calc
      _ ≤ |f₂/P^2| + |R*f₁/P^3| := abs_sub _ _
      _ ≤ 16*|f₂| + 64*|R| * |f₁| := by
        have ha := hterm f₂ 2
        have hb := hterm (R*f₁) 3
        rw [abs_mul] at hb
        norm_num at ha hb
        linarith only [ha,hb]
      _ ≤ 16*(M/(u*W*v)) + 64*(A/v)*(M/(u*W)) := by gcongr
      _ = C/(u*W*v) := by dsimp [C]; ring

end CriticalCollapse.Cond
