module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.RadialConversion
public import CriticalCollapse.Proofs.GarfEight.Bounds
public import CriticalCollapse.Proofs.GarfProv.Bridge
public import CriticalCollapse.Proofs.Ren227.Taylor
public import CriticalCollapse.Proofs.Locex173.WcAux

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull
open scoped Function

private theorem radialErrorWeights {u v d r M A : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hvu : v ≤ u) (hr : 0 ≤ r) (hM : 1 ≤ M)
    (hrU : r ≤ M*u) (hScale : u^2 * (u/v)^d ≤ A) :
    let W := Real.sqrt u * Real.sqrt v
    r^2 * u^(d-1/2) * v^(-d-1/2) ≤ M^2*A/W ∧
    r * u^d * v^(-d-1) ≤ M*A/(W*v) ∧
    u^(d+1) * v^(-d-2) ≤ A/(W*v^2) ∧
    r * (u/v)^(d+1) ≤ M*A/v ∧
    u^(d+2) * v^(-d-2) ≤ A/v^2 := by
  intro W
  let H := (u/v)^d
  have hH : 0 ≤ H := Real.rpow_nonneg (div_nonneg hu.le hv.le) _
  have hW : 0 < W := mul_pos (Real.sqrt_pos.mpr hu) (Real.sqrt_pos.mpr hv)
  have hWU : W ≤ u := by
    calc
      Real.sqrt u * Real.sqrt v ≤ Real.sqrt u * Real.sqrt u :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvu) (Real.sqrt_nonneg _)
      _ = u := by rw [← pow_two, Real.sq_sqrt hu.le]
  have hH' : H = u^d/v^d := Real.div_rpow hu.le hv.le _
  have hE1 : u^(d-1/2) * v^(-d-1/2) = H/W := by
    rw [hH', Real.rpow_sub hu, show -d-1/2 = -(d+1/2) by ring, Real.rpow_neg hv.le,
      Real.rpow_add hv, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    dsimp [W]
    ring
  have hE2 : u^d * v^(-d-1) = H/v := by
    rw [hH', show -d-1 = -(d+1) by ring, Real.rpow_neg hv.le,
      Real.rpow_add hv, Real.rpow_one]
    ring
  have hE3 : u^(d+1) * v^(-d-2) = u*H/v^2 := by
    rw [hH', show -d-2 = -(d+2) by ring, Real.rpow_neg hv.le,
      Real.rpow_add hu, Real.rpow_add hv, Real.rpow_one, Real.rpow_two]
    ring
  have hE4 : (u/v)^(d+1) = H*(u/v) := by rw [Real.rpow_add (div_pos hu hv), Real.rpow_one]
  have hE5 : u^(d+2) * v^(-d-2) = u^2*H/v^2 := by
    rw [hH', show -d-2 = -(d+2) by ring, Real.rpow_neg hv.le,
      Real.rpow_add hu, Real.rpow_add hv, Real.rpow_two, Real.rpow_two]
    ring
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hRU : r*u*H ≤ M*A := by
    calc
      _ ≤ (M*u)*u*H := by gcongr
      _ = M*(u^2*H) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hScale hM0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, hE1, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hW.le
    calc
      _ ≤ (M*u)^2*H := by gcongr
      _ = M^2*(u^2*H) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hScale (sq_nonneg M)
  · rw [mul_assoc, hE2]
    apply (le_div_iff₀ (mul_pos hW hv)).mpr
    have h : r*W*H ≤ M*A := (by gcongr : r*W*H ≤ r*u*H).trans hRU
    convert h using 1
    field_simp
  · rw [hE3]
    apply (le_div_iff₀ (mul_pos hW (sq_pos_of_pos hv))).mpr
    have h : u*W*H ≤ A := (by gcongr : u*W*H ≤ u*u*H).trans (by simpa [pow_two] using hScale)
    convert h using 1
    field_simp
  · rw [hE4, show r*(H*(u/v)) = (r*u*H)/v by ring]
    exact div_le_div_of_nonneg_right hRU hv.le
  · rw [hE5]
    exact div_le_div_of_nonneg_right hScale (sq_nonneg v)

/-- Weighted cubic scalar conversion at a paired double-null point. The
absolute radius and scalar remainder rows are the projections used from
the weighted C³ predecessor. -/
theorem scalar_bondi_radial_weights
    {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {c M A : ℝ}
    (hD : UniqueDiffOn ℝ D) (hCompact : IsCompact D)
    (hSlices : ∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected)
    (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 3 φ D)
    (hLower : ∀ q ∈ D, 1/4 ≤ partialV D r q)
    (hDomain : D ⊆ GarfExact.D0) (hp : p ∈ D)
    (hc : |c| ≤ 1) (hM : 1 ≤ M) (hA : 0 ≤ A)
    (hr0 : 0 ≤ r p) (hrU : r p ≤ M*|p.1|)
    (hScale : |p.1|^2 * |p.1/p.2|^(c^2) ≤ A)
    (hR2 : |partialV D (partialV D r) p| ≤ M * (r p*|p.1/p.2|^(c^2+1)))
    (hR3 : |partialV D (partialV D (partialV D r)) p| ≤ M * (|p.1|^(c^2+2)*|p.2|^(-c^2-2)))
    (hV1 : |partialV D (fun q => φ q-garfinklePhi c q) p| ≤
      M*(r p^2*|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)))
    (hV2 : |partialV D (partialV D (fun q => φ q-garfinklePhi c q)) p| ≤
      M*(r p*|p.1|^(c^2)*|p.2|^(-c^2-1)))
    (hV3 : |partialV D (partialV D (partialV D (fun q => φ q-garfinklePhi c q))) p| ≤
      M*(|p.1|^(c^2+1)*|p.2|^(-c^2-2))) :
    let chart := Gt36.bondiMap r
    let B := chart '' D
    let f := φ ∘ Function.invFunOn chart D
    let K := M^2*A
    let T := (64+1024*K+3072*K^2)*(1+M^3*A)
    ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      |((partialV B)^[k] f) (chart p)| ≤
        T/(Real.sqrt |p.1| * Real.sqrt |p.2| * |p.2|^(k-1)) := by
  intro chart B f K T k hk₁ hk₃
  let u := |p.1|
  let v := |p.2|
  let W := Real.sqrt u * Real.sqrt v
  let B₀ := 1+M^3*A
  have hpG := hDomain hp
  have hpU := hpG.1.trans_lt hpG.2
  have hu : 0 < u := abs_pos.mpr hpU.ne
  have hv : 0 < v := abs_pos.mpr hpG.2.ne
  have hvu : v ≤ u := by
    dsimp only [v,u]
    rw [abs_of_neg hpG.2, abs_of_neg hpU]
    exact neg_le_neg hpG.1
  have hW : 0 < W := mul_pos (Real.sqrt_pos.mpr hu) (Real.sqrt_pos.mpr hv)
  have hScale' : u^2 * (u/v)^(c^2) ≤ A := by simpa only [u,v,abs_div] using hScale
  obtain ⟨e₁,e₂,e₃,j₂,j₃⟩ := radialErrorWeights hu hv hvu hr0 hM hrU hScale'
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hM2 : M ≤ M^2 := by nlinarith only [mul_nonneg hM0 (sub_nonneg.mpr hM)]
  have hM3 : M^2 ≤ M^3 := by nlinarith only [mul_nonneg (sq_nonneg M) (sub_nonneg.mpr hM)]
  have hM3' : M ≤ M^3 := hM2.trans hM3
  have hR2' : |partialV D (partialV D r) p| ≤ K/v := by
    rw [abs_div] at hR2
    exact hR2.trans ((mul_le_mul_of_nonneg_left j₂ hM0).trans_eq (by dsimp [K]; ring))
  have hR3' : |partialV D (partialV D (partialV D r)) p| ≤ K/v^2 := by
    refine hR3.trans ((mul_le_mul_of_nonneg_left j₃ hM0).trans ?_)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hM2 hA) (sq_nonneg v)
  let G := GarfExact.phi c
  let R := fun q => φ q-garfinklePhi c q
  have hG : ContDiffOn ℝ 3 G GarfExact.D0 := (GarfExact.garfExact_smooth c).2.of_le (by norm_num)
  have hR : ContDiffOn ℝ 3 R D :=
    (hφ.sub (hG.mono hDomain)).congr (fun q hq => by
      change φ q - garfinklePhi c q = φ q - GarfExact.phi c q
      rw [GarfProv.phi_eq c (hDomain hq)])
  have heq : EqOn φ (fun q => R q+G q) D := by
    intro q hq
    dsimp only [R,G]
    rw [GarfProv.phi_eq c (hDomain hq), sub_add_cancel]
  have jets (j : ℕ) (hj : j ≤ 3) :
      ((partialV D)^[j] φ) p =
        ((partialV D)^[j] R) p + ((partialV GarfExact.D0)^[j] G) p := by
    rw [Calc.iterate_partialV_congr j heq hp,
      Locex173.iterate_partialV_add hD j
        (hR.of_le (by exact_mod_cast hj)) ((hG.mono hDomain).of_le (by exact_mod_cast hj)) hp]
    exact congrArg (((partialV D)^[j] R) p + ·)
      (Ren227.iterate_partialV_subset hDomain hD GarfExact.garfExact_uniqueDiff hG hj hp)
  obtain ⟨_,g₁,_,g₂,_,g₃,_,_⟩ := GarfEight.garfEight_sourceBounds c hc hpG
  have n₁ : |p.1*p.2|^(-(1:ℝ)/2) = 1/W := by
    rw [abs_mul, Real.mul_rpow hu.le hv.le, show -(1:ℝ)/2 = -(1/2) by ring,
      Real.rpow_neg hu.le, Real.rpow_neg hv.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    dsimp only [W,u,v]
    ring
  have n₂ : u^(-(1:ℝ)/2) * v^(-(3:ℝ)/2) = 1/(W*v) := by
    rw [show -(3:ℝ)/2 = -(1/2) + (-1) by ring, Real.rpow_add hv,
      show -(1:ℝ)/2 = -(1/2) by ring, Real.rpow_neg hu.le,
      Real.rpow_neg hv.le, Real.rpow_neg_one, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    dsimp only [W]
    ring
  have n₃ : u^(-(1:ℝ)/2) * v^(-(5:ℝ)/2) = 1/(W*v^2) := by
    rw [show -(5:ℝ)/2 = -(1/2) + (-2) by ring, Real.rpow_add hv,
      show -(1:ℝ)/2 = -(1/2) by ring, Real.rpow_neg hu.le,
      Real.rpow_neg hv.le, Real.rpow_neg hv.le, Real.rpow_two,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    dsimp only [W]
    ring
  have j1 : |partialV D φ p| ≤ B₀/W := by
    rw [← Function.iterate_one (partialV D), jets 1 (by norm_num)]
    simp only [Function.iterate_one]
    calc
      _ ≤ |partialV D R p| + |partialV GarfExact.D0 G p| := abs_add_le _ _
      _ ≤ M*(M^2*A/W) + 1/W :=
        add_le_add (hV1.trans (mul_le_mul_of_nonneg_left e₁ hM0)) (g₁.trans_eq n₁)
      _ = _ := by dsimp [B₀]; ring
  have j2 : |partialV D (partialV D φ) p| ≤ B₀/(W*v) := by
    have hj := jets 2 (by norm_num)
    change partialV D (partialV D φ) p = _ at hj
    rw [hj]
    calc
      _ ≤ |partialV D (partialV D R) p| + |partialV GarfExact.D0 (partialV GarfExact.D0 G) p| :=
        abs_add_le _ _
      _ ≤ M*(M*A/(W*v)) + 1/(W*v) :=
        add_le_add (hV2.trans (mul_le_mul_of_nonneg_left e₂ hM0)) (g₂.trans_eq n₂)
      _ ≤ _ := by
        rw [show M*(M*A/(W*v))+1/(W*v) = (1+M^2*A)/(W*v) by ring]
        exact div_le_div_of_nonneg_right
          (add_le_add_right (mul_le_mul_of_nonneg_right hM3 hA) 1) (mul_nonneg hW.le hv.le)
  have j3 : |partialV D (partialV D (partialV D φ)) p| ≤ B₀/(W*v^2) := by
    have hj := jets 3 (by norm_num)
    change partialV D (partialV D (partialV D φ)) p = _ at hj
    rw [hj]
    calc
      _ ≤ |partialV D (partialV D (partialV D R)) p| +
          |partialV GarfExact.D0 (partialV GarfExact.D0 (partialV GarfExact.D0 G)) p| :=
        abs_add_le _ _
      _ ≤ M*(A/(W*v^2)) + 1/(W*v^2) :=
        add_le_add (hV3.trans (mul_le_mul_of_nonneg_left e₃ hM0)) (g₃.trans_eq n₃)
      _ ≤ _ := by
        rw [show M*(A/(W*v^2))+1/(W*v^2) = (1+M*A)/(W*v^2) by ring]
        exact div_le_div_of_nonneg_right
          (add_le_add_right (mul_le_mul_of_nonneg_right hM3' hA) 1) (mul_nonneg hW.le (sq_nonneg v))
  obtain ⟨_,_,_,_,b₁,b₂,b₃⟩ := (bcl_on_compactBondiImage hD hCompact hSlices hr hφ hLower).2 p hp
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg M) hA
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hT1 : 4*B₀ ≤ T := by
    change 4*B₀ ≤ (64+1024*K+3072*K^2)*B₀
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hK, sq_nonneg K]) hB₀
  have hT2 : (16+64*K)*B₀ ≤ T := by
    change (16+64*K)*B₀ ≤ (64+1024*K+3072*K^2)*B₀
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hK, sq_nonneg K]) hB₀
  have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl | rfl
  · change |partialV B f (chart p)| ≤ T/(W*v^0)
    rw [pow_zero, mul_one]
    exact b₁.trans ((mul_le_mul_of_nonneg_left j1 (by norm_num)).trans
      (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hT1 hW.le))
  · change |partialV B (partialV B f) (chart p)| ≤ T/(W*v^1)
    rw [pow_one]
    calc
      _ ≤ _ := b₂
      _ ≤ 16*(B₀/(W*v))+64*(K/v)*(B₀/W) := by gcongr
      _ = (16+64*K)*B₀/(W*v) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hT2 (mul_nonneg hW.le hv.le)
  · change |partialV B (partialV B (partialV B f)) (chart p)| ≤ T/(W*v^2)
    calc
      _ ≤ _ := b₃
      _ ≤ 64*(B₀/(W*v^2))+768*(K/v)*(B₀/(W*v))+
          256*(K/v^2)*(B₀/W)+3072*(K/v)^2*(B₀/W) := by gcongr
      _ = _ := by
        change _ = (64+1024*K+3072*K^2)*B₀/(W*v^2)
        field_simp
        ring

end CriticalCollapse.Cond
