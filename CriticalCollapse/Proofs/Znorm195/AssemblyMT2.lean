module

public import CriticalCollapse.Proofs.Znorm195.TopSupMT2
public import CriticalCollapse.Proofs.Flat.AB2Holder
public import CriticalCollapse.Proofs.YClass.Y1

@[expose] public section
namespace CriticalCollapse.Znorm195
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 SmallSet2 Loc4 Loc4b Flat Abel GtCt14
open Loc4Tame157 Znorm186 _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-MT2 (CONSTANT_SCOPE): the AB2
constant `C_A2 = 4 + C_a + C_M` is at least one. -/
theorem ctxMt2_cA2_one_le {α : ℝ} (hα : 1/2 < α) :
    1 ≤ 4 + gtCtAb2Ca α + gtCtAb2CM α := by
  have hβ : 0 < α - 1/2 := by linarith
  have h1 : 0 ≤ YClass.yc1 α := YClass.yc1_nonneg hα
  have h2 : 0 ≤ YClass.yc2 α := le_trans zero_le_one (le_max_left _ _)
  have hCa : 0 ≤ gtCtAb2Ca α := by
    unfold gtCtAb2Ca
    have := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (-1 - (α - 1/2))
    positivity
  have hCM : 0 ≤ gtCtAb2CM α := by
    unfold gtCtAb2CM
    have := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (1 + (α - 1/2))
    positivity
  linarith

/-- Graph node CTX-MT2, conclusion (b): under the
node's hypotheses and threshold `δ ≤ δ_M2(k,z₁)`, the actual top sup norm
satisfies `T(X) ≤ 2𝒮 + 30k⁵`, `𝒮 = ‖F‖_{C^{2,β}} + Z₂(X)`, where
`‖F‖_{C^{2,β}(J)} = ‖F‖_{C²(J)} + [F″]_β`. (The proof gives the
stronger `T ≤ 2‖F″‖ + 30k⁵`, `ctxMt2_topSup`.) -/
theorem ctxMt2_b {Λ α t₀ δ k z₁ : ℝ} {F : ℝ → ℝ}
    (_hΛ : Λ < 0) (_hα : 1/2 < α) (_hα1 : α < 1) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (_hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ)) (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) < ⊤)
    {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ)
    (_hZ2 : zTwo α (deltaJ t₀ δ) X ≠ ⊤)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (_hz : levelOneSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal z₁)
    (hw : δ ≤ mt2Delta (α-1/2) (cA α) (4 + gtCtAb2Ca α + gtCtAb2CM α) k z₁) :
    topTripleNorm 2 (deltaJ t₀ δ) X ≤
      2*((fC2Norm t₀ δ F + etaJ t₀ δ α 2 F) + (zTwo α (deltaJ t₀ δ) X).toReal) + 30*k^5 := by
  have hk : 1 ≤ k := hκ.1
  have hδ1 : δ ≤ 1 := hw.trans (min_le_left _ _)
  have hw1 : δ ≤ (28*k^3)⁻¹ := (hw.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hsmall : 28*k^3*δ ≤ 1 := by
    have hkp : 0 < 28*k^3 := by positivity
    have hh := mul_le_mul_of_nonneg_left hw1 hkp.le
    rwa [mul_inv_cancel₀ hkp.ne'] at hh
  have hT := ctxMt2_topSup hδ hδ1 hsmall hF hX hκ
  have hsemi := Loc4Ball156.semi_toReal_le_fC2Norm hδ hF (j := 2) le_rfl
  have hη : 0 ≤ etaJ t₀ δ α 2 F := ENNReal.toReal_nonneg
  have hZ : 0 ≤ (zTwo α (deltaJ t₀ δ) X).toReal := ENNReal.toReal_nonneg
  linarith

/-- Graph node CTX-MT2: the real-number core of
step 4, once the five displayed inequalities are available. -/
theorem ctxMt2_a_arith {CA C2 l k d Fn Z η T fY KY Nx : ℝ}
    (hCA : 0 ≤ CA) (hC2 : 1 ≤ C2) (hl1 : 1 ≤ l) (_hk0 : 0 ≤ k) (hk5 : 64*k^5 ≤ l^5)
    (hd : 0 ≤ d) (hFn0 : 0 ≤ Fn) (hZ0 : 0 ≤ Z) (hηFn : η ≤ Fn)
    (hAB : Fn ≤ C2*(fY + KY)) (hINV : KY ≤ 4*Nx)
    (hc : Nx ≤ d*(110*l^3+180*l^2*T+432*l^2*Z))
    (hZ : Z ≤ CA*η + d*(220*l^5+300*l^3*T+600*l^3*Z))
    (hT : T ≤ 2*(Fn+Z) + 30*k^5)
    (hsmall : 30000*(1+CA)*C2*l^8*d ≤ 1/2) :
    Fn + Z ≤ 2*(1+CA)*C2*fY + 1 := by
  obtain ⟨S, hSdef⟩ : ∃ S, S = Fn + Z := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P, P = (1+CA)*C2 := ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E, E = 110*l^3+180*l^2*T+432*l^2*Z := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G, G = 220*l^5+300*l^3*T+600*l^3*Z := ⟨_, rfl⟩
  rw [← hEdef] at hc
  rw [← hGdef] at hZ
  rw [← hSdef] at hT
  have hS0 : 0 ≤ S := by rw [hSdef]; exact add_nonneg hFn0 hZ0
  have hC20 : 0 ≤ C2 := by linarith
  have hP : 1 ≤ P := by
    have := mul_le_mul_of_nonneg_right (show 1 ≤ 1+CA by linarith) hC20
    rw [hPdef]; linarith
  have hl0 : 0 ≤ l := by linarith
  have hKY : KY ≤ 4*(d*E) := by linarith
  have hFn : Fn ≤ C2*fY + C2*(4*(d*E)) := by
    have := mul_le_mul_of_nonneg_left hKY hC20
    linarith [mul_add C2 fY KY]
  have hS1 : S ≤ P*fY + d*(4*P*E + G) := by
    have h1 := mul_le_mul_of_nonneg_left hFn hCA
    have h2 := mul_le_mul_of_nonneg_left hηFn hCA
    have e1 : P*fY + d*(4*P*E + G) = C2*fY + C2*(4*(d*E)) + CA*(C2*fY + C2*(4*(d*E))) + d*G := by
      rw [hPdef]; ring
    rw [e1, hSdef]
    linarith
  have hZS : Z ≤ S := by rw [hSdef]; linarith
  have hl28 : l^2 ≤ l^8 := pow_le_pow_right₀ hl1 (by norm_num)
  have hl38 : l^3 ≤ l^8 := pow_le_pow_right₀ hl1 (by norm_num)
  have hl58 : l^5 ≤ l^8 := pow_le_pow_right₀ hl1 (by norm_num)
  have hl78 : l^7 ≤ l^8 := pow_le_pow_right₀ hl1 (by norm_num)
  have hl2k : 64*(l^2*k^5) ≤ l^8 := by
    have h := mul_le_mul_of_nonneg_left hk5 (sq_nonneg l)
    have e : l^2*l^5 = l^7 := by ring
    have e2 : l^2*(64*k^5) = 64*(l^2*k^5) := by ring
    rw [e, e2] at h
    linarith
  have hl3k : 64*(l^3*k^5) ≤ l^8 := by
    have h := mul_le_mul_of_nonneg_left hk5 (pow_nonneg hl0 3)
    have e : l^3*l^5 = l^8 := by ring
    have e2 : l^3*(64*k^5) = 64*(l^3*k^5) := by ring
    rw [e, e2] at h
    linarith
  have hl8' : 0 ≤ l^8 := by positivity
  have hE : E ≤ 200*l^8 + 792*(l^8*S) := by
    have a := mul_le_mul_of_nonneg_left hT (sq_nonneg l)
    have b := mul_le_mul_of_nonneg_left hZS (sq_nonneg l)
    have c := mul_le_mul_of_nonneg_right hl28 hS0
    have e : l^2*(2*S+30*k^5) = 2*(l^2*S) + 30*(l^2*k^5) := by ring
    rw [e] at a
    have e3 : E = 110*l^3+180*(l^2*T)+432*(l^2*Z) := by rw [hEdef]; ring
    rw [e3]
    linarith
  have hG : G ≤ 400*l^8 + 1200*(l^8*S) := by
    have a := mul_le_mul_of_nonneg_left hT (pow_nonneg hl0 3)
    have b := mul_le_mul_of_nonneg_left hZS (pow_nonneg hl0 3)
    have c := mul_le_mul_of_nonneg_right hl38 hS0
    have e : l^3*(2*S+30*k^5) = 2*(l^3*S) + 30*(l^3*k^5) := by ring
    rw [e] at a
    have e3 : G = 220*l^5+300*(l^3*T)+600*(l^3*Z) := by rw [hGdef]; ring
    rw [e3]
    linarith
  have hl8 : 0 ≤ l^8 := by positivity
  have hl8S : 0 ≤ l^8*S := mul_nonneg hl8 hS0
  have hbr : 4*P*E + G ≤ 30000*P*l^8*(1+S) := by
    have a := mul_le_mul_of_nonneg_left hE (by linarith : 0 ≤ 4*P)
    have b : 400*l^8 + 1200*(l^8*S) ≤ P*(400*l^8 + 1200*(l^8*S)) :=
      le_mul_of_one_le_left (by positivity) hP
    have e : 30000*P*l^8*(1+S) = 30000*(P*l^8) + 30000*(P*(l^8*S)) := by ring
    have e2 : 4*P*(200*l^8 + 792*(l^8*S)) = 800*(P*l^8) + 3168*(P*(l^8*S)) := by ring
    have e3 : P*(400*l^8 + 1200*(l^8*S)) = 400*(P*l^8) + 1200*(P*(l^8*S)) := by ring
    have e4 : 4*P*E = 4*P*E := rfl
    have p1 : 0 ≤ P*l^8 := by positivity
    have p2 : 0 ≤ P*(l^8*S) := mul_nonneg (by linarith) hl8S
    rw [e2] at a
    rw [e3] at b
    rw [e]
    linarith
  have hfinal : S ≤ P*fY + (30000*P*l^8) * d * (1+S) := by
    have h := mul_le_mul_of_nonneg_left hbr hd
    have e : (30000*P*l^8) * d * (1+S) = d*(30000*P*l^8*(1+S)) := by ring
    rw [e]
    linarith
  have hsmall' : (30000*P*l^8) * d ≤ 1/2 := by
    have e : 30000*P*l^8*d = 30000*(1+CA)*C2*l^8*d := by rw [hPdef]; ring
    rw [e]; exact hsmall
  have hres := ctxMt2_absorb hS0 hsmall' hfinal
  have e : 2*(1+CA)*C2*fY + 1 = 2*(P*fY) + 1 := by rw [hPdef]; ring
  rw [e, ← hSdef]
  exact hres

/-- Graph node CTX-MT2, conclusion (a) from the
two trace inputs of step 4: given the AB2 bound
`‖F‖_{C^{2,β}} ≤ C_A2(‖f‖_𝒴 + ‖𝒦‖_𝒴)` for (★★) and the INV′ bound
`‖𝒦‖_𝒴 ≤ 4‖S[N]‖_{𝒳_α}`, the proved estimates (b), (c) and the REP/DS
Hölder estimate absorb to `𝒮 ≤ 2(1+C_A)C_A2‖f‖_𝒴 + 1`. Here `fY`, `KY`
are the 𝒴-norms of the vertex-cone trace `f` and of `𝒦 = S[N](t₀,·)`;
this theorem is conditional on those two trace instantiations. -/
theorem ctxMt2_a_of_traceInputs {Λ α t₀ δ k z₁ fY KY : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ) (hz₁ : 0 ≤ z₁)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ)) (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) < ⊤)
    {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ)
    (hZ2 : zTwo α (deltaJ t₀ δ) X ≠ ⊤)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hz : levelOneSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal z₁)
    (hw : δ ≤ mt2Delta (α-1/2) (cA α) (4 + gtCtAb2Ca α + gtCtAb2CM α) k z₁)
    (hAB : fC2Norm t₀ δ F + etaJ t₀ δ α 2 F ≤ (4 + gtCtAb2Ca α + gtCtAb2CM α)*(fY + KY))
    (hINV : KY ≤ 4*(fieldCkNorm 2 (deltaJ t₀ δ) (sideS (scalarSource t₀ δ X)) +
      fieldCombinedSemi 2 (α-1/2) α (deltaJ t₀ δ) (sideS (scalarSource t₀ δ X)))) :
    (fC2Norm t₀ δ F + etaJ t₀ δ α 2 F) + (zTwo α (deltaJ t₀ δ) X).toReal ≤
      2*(1 + cA α)*(4 + gtCtAb2Ca α + gtCtAb2CM α)*fY + 1 := by
  have hk : 1 ≤ k := hκ.1
  have hk0 : 0 ≤ k := by linarith
  have hδ1 : δ ≤ 1 := hw.trans (min_le_left _ _)
  have hC2 := ctxMt2_cA2_one_le hα
  have hCA : 0 ≤ cA α := by
    show 0 ≤ 20 + 9/(1-α)
    have : 0 < 1 - α := by linarith
    positivity
  have hboth := ctxMt2_threshold_both (β := α-1/2) hk hz₁ hCA (by linarith) (by linarith) hδ.le hw
  have hT := ctxMt2_b hΛ hα hα1 hδ hF hFH hX hZ2 hκ hz hw
  have hη0 : 0 ≤ etaJ t₀ δ α 2 F := ENNReal.toReal_nonneg
  have hZ0 : 0 ≤ (zTwo α (deltaJ t₀ δ) X).toReal := ENNReal.toReal_nonneg
  have hz2 : levelTwoSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal (zTwo α (deltaJ t₀ δ) X).toReal := by
    rw [levelTwoSize_eq_zTwo, ENNReal.ofReal_toReal hZ2]
  have hc := ctxMt2_sourceNorm hδ hδ1 hα hα1 hz₁ hZ0 hX hκ hz hz2
  have hhol := ctxMt2_holder_estimate hδ hδ1 hα hα1 hz₁ hZ0 hF hFH hX hκ hz hz2
  have hd : 0 ≤ δ^(1-(α-1/2)) := Real.rpow_nonneg hδ.le _
  have hl1 : 1 ≤ mt2Ell k z₁ := by
    show 1 ≤ 64*k^3*(1+z₁)
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hk 3]
  have hT0 := topTripleNorm_nonneg 2 (deltaJ t₀ δ) X
  have hZle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhol
  rw [ENNReal.toReal_ofReal (by
    have := mul_nonneg hCA hη0
    have : 0 ≤ mt2Ell k z₁ := by linarith
    positivity)] at hZle
  have hk5 : 64*k^5 ≤ (mt2Ell k z₁)^5 := by
    have hk3 : k ≤ k^3 := by
      have := pow_le_pow_right₀ hk (show 1 ≤ 3 by norm_num); simpa using this
    have h64 : 64*k ≤ mt2Ell k z₁ := by
      show 64*k ≤ 64*k^3*(1+z₁)
      nlinarith [pow_nonneg hk0 3, mul_nonneg (pow_nonneg hk0 3) hz₁]
    have hkl : k ≤ mt2Ell k z₁ := by linarith
    have h4 : k^4 ≤ (mt2Ell k z₁)^4 := pow_le_pow_left₀ hk0 hkl 4
    have e1 : k^5 = k^4*k := by ring
    have e2 : (mt2Ell k z₁)^5 = (mt2Ell k z₁)^4*(mt2Ell k z₁) := by ring
    rw [e1, e2]
    nlinarith [mul_le_mul h4 h64 (by linarith) (pow_nonneg (by linarith : (0:ℝ) ≤ mt2Ell k z₁) 4)]
  have hsmall : 30000*(1+cA α)*(4 + gtCtAb2Ca α + gtCtAb2CM α)*(mt2Ell k z₁)^8*δ^(1-(α-1/2)) ≤ 1/2 :=
    hboth.2
  exact ctxMt2_a_arith hCA hC2 hl1 hk0 hk5 hd (add_nonneg (fC2Norm_nonneg _ _ _) hη0) hZ0
    (by linarith [fC2Norm_nonneg t₀ δ F]) hAB hINV hc hZle hT hsmall

end CriticalCollapse.Znorm195
