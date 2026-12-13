module

public import CriticalCollapse.Proofs.B03265.CornerInitialProfile
public import CriticalCollapse.Proofs.Gcc258.BncRoot
public import CriticalCollapse.Proofs.Loc4Inv163.Bridge

@[expose] public section
namespace CriticalCollapse.B03265
open Set Loc4 Loc4b GtCt14 SmallSet2.Unique CentreExt GGGou2 Gcc258 Bnc238

/-- Graph node BNC09-03, word-interface conversion:
the source Boolean coordinate fold is exactly the frozen derivative word. -/
theorem bnc0903_foldr_word (D : Set (ℝ × ℝ)) (w : List Bool) (f : ℝ × ℝ → ℝ) :
    w.foldr (fun b g => pd D b g) f = wordPartial D w f := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.foldr_cons,ih]
    cases b <;> rfl

/-- Graph node BNC09-03, source C² coordinate conversion: a uniform radial/time C² bound gives a uniform null C²
bound on the entire closed centre triangle. -/
theorem bnc0903_null_c2Norm {a δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (deltaJ a δ))
    (hn : Inv.fieldCkNorm 2 (deltaJ a δ) f ≤ K) :
    Inv.fieldCkNorm 2 (centreTriangle a (a+δ)) (toNullField f) ≤ 4*K := by
  have hu := uniqueDiffOn_deltaJ a hδ
  have hcl := subset_closure_interior_deltaJ a hδ
  have hb (n : ℕ) (hn2 : n ≤ 2) (d : Fin n → Bool) (p : ℝ × ℝ) (hp : p ∈ deltaJ a δ) :
      |((List.ofFn d).foldr (fun b g => pd (deltaJ a δ) b g) f) p| ≤ K := by
    rw [bnc0903_foldr_word]
    exact (bnc0903_word_le_ckNorm (isCompact_deltaJ a δ) hu hcl hf (List.ofFn d)
      (by simpa using hn2) hp).trans hn
  have h0 := bnc0901S_null_word_bound hδ hK 0 (hf.of_le (by norm_num)) (hb 0 (by omega))
  have h1 := bnc0901S_null_word_bound hδ hK 1 (hf.of_le (by norm_num)) (hb 1 (by omega))
  have h2 := bnc0901S_null_word_bound hδ hK 2 hf (hb 2 (by omega))
  apply bnc0903_c2Norm_bound (uniqueDiffOn_centreTriangle (by linarith))
    (fun p hp => mem_closure_interior_centreTriangle (by linarith) hp)
    (gtCt14Uniqueness_nullRegular hf) (by positivity)
  intro p hp
  have hv := h0 (fun i => Fin.elim0 i) p hp
  have hU := h1 (fun _ => true) p hp
  have hV := h1 (fun _ => false) p hp
  have hUU := h2 ![true,true] p hp
  have hUV := h2 ![true,false] p hp
  have hVV := h2 ![false,false] p hp
  simp only [List.ofFn_succ,List.ofFn_zero,List.foldr_cons,List.foldr_nil,pd,
    Matrix.cons_val_zero,Matrix.cons_val_one,Fin.succ_zero_eq_one,pow_zero,pow_one,
    one_mul,ite_true,Bool.false_eq_true,ite_false] at hv hU hV hUU hUV hVV
  norm_num only [Nat.cast_ofNat,pow_succ,pow_zero] at hUU hUV hVV
  exact ⟨by linarith,by linarith,by linarith,hUU,hUV,hVV⟩

/-- Graph node BNC09-03, actual Sigma low norms: the landed BNC09-01S/GT-CT-14 ball supplies uniform C² scalar
and lapse bounds in null coordinates, before epsilon or the rectangle. -/
theorem bnc0903_sigma_c2Norm {Λ M a δ : ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    (hδ14 : δ ≤ delta14' M) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc a (a+δ)))
    (hMF : 4*(1+|Λ|+fC2Norm a δ F^2) ≤ M)
    {X : Triple} (hX : X ∈ classUJ Λ F a δ) :
    Inv.fieldCkNorm 2 (centreTriangle a (a+δ)) (toNullField X.2.2) ≤ 4*(M+1) ∧
    Inv.fieldCkNorm 2 (centreTriangle a (a+δ)) (toNullField X.2.1) ≤ 4*(M+1) := by
  have hM : 4 ≤ M := by nlinarith [abs_nonneg Λ,sq_nonneg (fC2Norm a δ F)]
  have hd := (delta14'_spec (by linarith : 0 ≤ M) hδ14).1
  obtain ⟨-,hdM,-,hf2,-,-,-,hB,-,-⟩ := Bnc238.bnc0900_subtriangle_setup
    hΛ hδ hd hF hMF hX (h := 0) hδ (Subset.refl _) (by simp)
  have hsmall : δ ≤ min 1 (Real.sqrt (2*M))⁻¹ := by
    have hs : 0 < Real.sqrt (2*M) := Real.sqrt_pos.mpr (by linarith)
    have hs2 := Real.sq_sqrt (by linarith : 0 ≤ 2*M)
    have hδ1 := (ball_small_parameters hδ hdM hMF).2.1
    have hsq : δ^2*(2*M) ≤ 1 := by nlinarith [sq_nonneg (δ*M),sq_nonneg (δ*(M-1))]
    refine le_min (by linarith) ?_
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hs).mpr
    have hp : 0 ≤ δ*Real.sqrt (2*M) := by positivity
    nlinarith
  obtain ⟨_,nw,nf⟩ := Loc4Inv163.lowOrder_of_ball hδ hΛ hf2 hMF hsmall hB
  have nwn := Loc4Inv163.ckNorm_le (isCompact_deltaJ a δ) (uniqueDiffOn_deltaJ a hδ)
    hX.2.1 (by linarith : 0 ≤ M+1) nw
  have nfn := Loc4Inv163.ckNorm_le (isCompact_deltaJ a δ) (uniqueDiffOn_deltaJ a hδ)
    hX.2.2.1 (by linarith : 0 ≤ M+1) nf
  exact ⟨bnc0903_null_c2Norm hδ (by linarith) hX.2.2.1 nfn,
    bnc0903_null_c2Norm hδ (by linarith) hX.2.1 nwn⟩

end CriticalCollapse.B03265
