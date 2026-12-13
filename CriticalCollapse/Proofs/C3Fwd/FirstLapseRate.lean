module

public import CriticalCollapse.Proofs.C3Fwd.FirstLapseEquation
public import CriticalCollapse.Proofs.ExtOwnerC.NormalRatesComplete
public import CriticalCollapse.Proofs.ExtOwnerC.FamilyHighBounds

/- The first-order argument from Prio15 is reproduced here so this development
   can use it directly. -/

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set P51x289

/-- Graph node P53G-CONV, analytic first-order step
: the actual auxiliary family has a uniform
first pure-u log-lapse Cauchy rate on every fixed closed rectangle.
All source estimates and the incoming derivative identity are proved
internally. No convergence, exterior extension or quantitative premise
is added. This is one induction step, not the complete CONV node. -/
theorem p53gConv_logPartialU_cauchy
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H χ η₁ η₂ η₃ η₄ : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    (hχ : 0 < χ) (hη₃ : 0 < η₃) (hη₃₁ : η₃ < η₁) (hη₁₂ : η₁ < η₂)
    (hη₂₄ : η₂ < η₄) (hη₄ : η₄ < Elem.b0c n^2+1-χ) :
    ∃ U Vstar : ℝ, 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ ε₀ > 0, ∃ C > 0,
    ∀ a T : ℝ, ε₀ < -a → |a| ≤ U → 0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    ∀ δ ε : ℝ, 0 < δ → δ < ε → ε ≤ ε₀ →
    ∀ p ∈ exteriorAux a ε₀ T,
      |partialU (exteriorAux a ε₀ T)
        (fun q => Real.log (F.lapse δ q)-Real.log (F.lapse ε q)) p| ≤ C*ε^χ := by
  obtain ⟨N,Un,Vn,hN,hUn,hUn1,hVn,hVn1,hrate⟩ :=
    ExtOwnerC.exteriorDifference_uniformNormalRates n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄
      hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  obtain ⟨P,_Cd,Ub,Vb,hP,_hCd,hUb,_hUb1,hVb,_hVb1,hboot⟩ :=
    ExtOwnerC.exteriorDifference_bootstrap n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄
      hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  obtain ⟨M,Uh,Vh,hM,hUh,_hUh1,hVh,_hVh1,hhigh⟩ :=
    ExtOwnerC.exteriorAuxiliaryFamily_highBounds n k hn hk Λ κ C_H hΛ hκ hCH
  refine ⟨min Un (min Ub Uh),min Vn (min Vb Vh),lt_min hUn (lt_min hUb hUh),
    (min_le_left _ _).trans hUn1,lt_min hVn (lt_min hVb hVh),(min_le_left _ _).trans hVn1,?_⟩
  intro ε₀ hε₀
  let Z := max 1 ε₀⁻¹
  let A := M*Z
  let Q := (N+P)*Z
  have hZ : 1 ≤ Z := le_max_left _ _
  have hAp : 0 < A := mul_pos (by linarith) (by linarith)
  have hQ : 0 < Q := mul_pos (by linarith) (by linarith)
  refine ⟨Q*(2*A+|Λ|/2),mul_pos hQ (by positivity),?_⟩
  intro a T hε₀in haU hT hTV B F δ ε hδ hδε hεε₀
  have hε : 0 < ε := hδ.trans hδε
  have hεin : ε < -a := hεε₀.trans_lt hε₀in
  have hδin : δ < -a := hδε.trans hεin
  have ha : a < -ε := by linarith
  have ha₀ : a < -ε₀ := by linarith
  have ha1 : |a| ≤ 1 := (haU.trans ((min_le_left _ _).trans hUn1)).trans (by norm_num)
  have hT1 : T ≤ 1 := (hTV.trans (min_le_left _ _)).trans hVn1
  let K := exteriorAux a ε₀ T
  let D := exteriorAux a ε T
  let Φ := fun p => F.scalar δ p-F.scalar ε p
  let w := Elem.b0c n^2+1
  have hw : 1 ≤ w := by dsimp [w]; linarith only [sq_nonneg (Elem.b0c n)]
  have hη₂ : 0 < η₂ := hη₃.trans (hη₃₁.trans hη₁₂)
  have hη₄p : 0 < η₄ := hη₂.trans hη₂₄
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc ha₀).prod (uniqueDiffOn_Icc hT)
  have hsε := F.solution ε hε hεin
  have hsδ := F.solution δ hδ hδin
  have hKD : K ⊆ D := prod_mono (Icc_subset_Icc le_rfl (by linarith)) Subset.rfl
  have hDδ : D ⊆ exteriorAux a δ T := prod_mono (Icc_subset_Icc le_rfl (by linarith)) Subset.rfl
  have hKδ := hKD.trans hDδ
  have hsKε := Model2.isDoubleNullSolution_mono hsε hKD hK
  have hsKδ := Model2.isDoubleNullSolution_mono hsδ hKδ hK
  have hΦ : ContDiffOn ℝ k Φ D := (hsδ.2.2.2.2.1.mono hDδ).sub hsε.2.2.2.2.1
  have hnorm := hrate a δ ε T hδ hδε hεin (haU.trans (min_le_left _ _)) hT
    (hTV.trans (min_le_left _ _)) B F
  have hb := (hboot a δ ε T hδ hδε hεin
    (haU.trans ((min_le_right _ _).trans (min_le_left _ _))) hT
    (hTV.trans ((min_le_right _ _).trans (min_le_left _ _))) B F).2.1
  have hhδ := hhigh a δ ε₀ T hδ (hδε.le.trans hεε₀) hε₀in
    (haU.trans ((min_le_right _ _).trans (min_le_right _ _))) hT
    (hTV.trans ((min_le_right _ _).trans (min_le_right _ _))) B F
  have hhε := hhigh a ε ε₀ T hε hεε₀ hε₀in
    (haU.trans ((min_le_right _ _).trans (min_le_right _ _))) hT
    (hTV.trans ((min_le_right _ _).trans (min_le_right _ _))) B F
  have weights (p : ℝ × ℝ) (hp : p ∈ K) :
      0 < |p.1| ∧ |p.1| ≤ 1 ∧ |p.1|⁻¹ ≤ Z := by
    have hpneg : p.1 < 0 := hp.1.2.trans_lt (neg_neg_of_pos hε₀)
    have hx : 0 < |p.1| := abs_pos.mpr hpneg.ne
    have hx1 : |p.1| ≤ 1 := by
      rw [abs_of_neg hpneg,abs_of_neg (ha₀.trans (neg_neg_of_pos hε₀))] at *
      linarith only [hp.1.1,ha1]
    have hεx : ε₀ ≤ |p.1| := by rw [abs_of_neg hpneg]; linarith only [hp.1.2]
    exact ⟨hx,hx1,(inv_le_inv₀ hx hε₀).mpr hεx |>.trans (le_max_right _ _)⟩
  have powZ (p : ℝ × ℝ) (hp : p ∈ K) (z : ℝ) (hz : -1 ≤ z) : |p.1|^z ≤ Z := by
    obtain ⟨hx,hx1,hxZ⟩ := weights p hp
    exact (Real.rpow_le_rpow_of_exponent_ge hx hx1 hz).trans
      (by simpa only [Real.rpow_neg_one] using hxZ)
  have hAB : ∀ p ∈ K, |partialU K (F.scalar δ) p| ≤ A ∧ |partialV K (F.scalar ε) p| ≤ A := by
    intro p hp
    have hd := hhδ p hp
    have he := hhε p hp
    constructor
    · have hh := hd.2.2.2.2 0 (by omega)
      simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_sub,Real.rpow_neg_one] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (weights p hp).2.2 (by linarith))
    · have hh := he.2.2.2.1 1 (by omega) (by omega)
      simp only [Function.iterate_one,Nat.cast_one,one_mul] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (powZ p hp w (by linarith)) (by linarith))
  have hdiff : ∀ p ∈ K, |partialV K Φ p| ≤ Q*ε^χ ∧
      |partialU K Φ p| ≤ Q*ε^χ ∧ |F.lapse δ p-F.lapse ε p| ≤ Q*ε^χ := by
    intro p hp
    have hpD := hKD hp
    have hNP : N ≤ Q := by dsimp [Q]; nlinarith only [hN,hP,hZ]
    have hPP : P ≤ Q := by dsimp [Q]; nlinarith only [hN,hP,hZ]
    have hpow := Real.rpow_nonneg hε.le χ
    have hn := hnorm p hpD
    have hvdiff := (hn.1 1 0 (by omega) (by omega))
    simp only [Function.iterate_one,Function.iterate_zero_apply] at hvdiff
    change |partialV D Φ p|+|partialV D (fun q => Real.log (F.lapse δ q)-Real.log (F.lapse ε q)) p|+|F.radius δ p-F.radius ε p| ≤ N*ε^χ at hvdiff
    have hUdiff := hn.2 0 (by omega)
    rw [Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc ha) hsε.2.1
      (hΦ.of_le (by exact_mod_cast (show 0+1 ≤ k by omega))) hpD] at hUdiff
    simp only [Function.iterate_zero_apply] at hUdiff
    have hpre := (hb p.1 hpD.1 p.2 hpD.2 0 (by omega)).2.2.2.2.2.1
    simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_add] at hpre
    refine ⟨?_,?_,?_⟩
    · rw [show partialV K Φ p = partialV D Φ p from
        P51x289.normal_subset hKD hK hsε.2.1 1 (hΦ.of_le (by exact_mod_cast (show 1 ≤ k by omega))) hp]
      have hh : |partialV D Φ p| ≤ N*ε^χ := by linarith only [hvdiff,abs_nonneg (partialV D (fun q => Real.log (F.lapse δ q)-Real.log (F.lapse ε q)) p),abs_nonneg (F.radius δ p-F.radius ε p)]
      exact hh.trans (mul_le_mul_of_nonneg_right hNP hpow)
    · rw [show partialU K Φ p = partialU D Φ p from
        P51x289.mixed_subset hKD hK hsε.2.1 0 (hΦ.of_le (by exact_mod_cast (show 0+1 ≤ k by omega))) hp]
      calc
        _ ≤ N*ε^χ*Z := hUdiff.trans (mul_le_mul_of_nonneg_left
          (powZ p hp (η₄-1) (by linarith)) (by positivity))
        _ ≤ Q*ε^χ := by
          dsimp only [Q]
          calc
            N*ε^χ*Z = (N*Z)*ε^χ := by ring
            _ ≤ ((N+P)*Z)*ε^χ := by gcongr; linarith
    · have hpV : p.2 ≤ 1 := hp.2.2.trans hT1
      have hpw : |p.1|^(w-1+η₂) ≤ 1 := Real.rpow_le_one (weights p hp).1.le
        (weights p hp).2.1 (by linarith)
      calc
        _ ≤ P*ε^χ*p.2*|p.1|^(w-1+η₂) := hpre
        _ ≤ P*ε^χ := by
          have hh : p.2*|p.1|^(w-1+η₂) ≤ 1 :=
            (mul_le_mul_of_nonneg_right hpV (Real.rpow_nonneg (abs_nonneg p.1) (w-1+η₂))).trans (by simpa only [one_mul] using hpw)
          have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ P*ε^χ by positivity)
          simpa only [mul_assoc,mul_one] using hm
        _ ≤ Q*ε^χ := mul_le_mul_of_nonneg_right hPP hpow
  have hbound := p53gConv_logDifference_partialU_bound ha₀ hT hAp.le hQ.le
    (Real.rpow_nonneg hε.le χ) hsKδ hsKε
    (fun p hp => F.radius_pos δ hδ hδin p (hKδ hp))
    (fun p hp => F.radius_pos ε hε hεin p (hKD hp))
    (fun u hu => (F.incoming δ hδ hδin u (hKδ (show (u,0) ∈ K from ⟨hu,le_rfl,hT.le⟩)).1).1.trans
      (F.incoming ε hε hεin u (hKD (show (u,0) ∈ K from ⟨hu,le_rfl,hT.le⟩)).1).1.symm) hAB hdiff
  intro p hp
  exact (hbound p hp).trans (by
    have hm := mul_le_mul_of_nonneg_left hT1
      (show 0 ≤ Q*(2*A+|Λ|/2) by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hε.le χ)])

end CriticalCollapse.C3Fwd
