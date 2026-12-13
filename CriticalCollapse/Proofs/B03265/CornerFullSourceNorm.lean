module

public import CriticalCollapse.Proofs.B03265.CornerReference

@[expose] public section
namespace CriticalCollapse.B03265
open Set Loc4 Loc4b GtCt14 SmallSet2.Unique CentreExt Gcc258 GGGou2 Bnc238

/-- Graph node BNC09-03, canonical word:
a block of u letters followed by v letters is the canonical mixed jet. -/
theorem bnc0903_canonical_word (D : Set (ℝ × ℝ)) (a b : ℕ) (f : ℝ × ℝ → ℝ) :
    wordPartial D (List.replicate a true ++ List.replicate b false) f =
      (partialU D)^[a] ((partialV D)^[b] f) := by
  induction a with
  | zero =>
    simp only [List.replicate_zero,List.nil_append,Function.iterate_zero,id_eq]
    induction b with
    | zero => rfl
    | succ b ih => simp only [List.replicate_succ,wordPartial,ih,Function.iterate_succ_apply']
  | succ a ih =>
    simp only [List.replicate_succ,List.cons_append,wordPartial,ih,Function.iterate_succ_apply']

/-- Graph node BNC09-03, complete norm coordinate conversion: every within-domain C^n norm transforms with factor 2^n
on the closed centre triangle, including its boundary. -/
theorem bnc0903_null_ckNorm {t δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) (n : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f (deltaJ t δ))
    (hn : Inv.fieldCkNorm n (deltaJ t δ) f ≤ K) :
    Inv.fieldCkNorm n (centreTriangle t (t+δ)) (toNullField f) ≤ (2:ℝ)^n*K := by
  have hu := uniqueDiffOn_deltaJ t hδ
  have hcl := subset_closure_interior_deltaJ t hδ
  apply bnc0903_ckNorm_of_canonical (uniqueDiffOn_centreTriangle (by linarith))
    (fun p hp => mem_closure_interior_centreTriangle (by linarith) hp)
    (gtCt14Uniqueness_nullRegular hf) (by positivity)
  intro a b hab p hp
  let w := List.replicate a true ++ List.replicate b false
  have hw : w.length=a+b := by simp [w]
  have hb (d : Fin (a+b) → Bool) (z : ℝ × ℝ) (hz : z ∈ deltaJ t δ) :
      |((List.ofFn d).foldr (fun j g => pd (deltaJ t δ) j g) f) z| ≤ K := by
    rw [bnc0903_foldr_word]
    exact (bnc0903_word_le_ckNorm (isCompact_deltaJ t δ) hu hcl hf (List.ofFn d)
      (by simpa using hab) hz).trans hn
  have hnull := bnc0901S_null_word_bound hδ hK (a+b)
    (hf.of_le (by exact_mod_cast hab)) hb
  let d : Fin (a+b) → Bool := fun i => w[i.1]'(by rw [hw]; exact i.2)
  have hd : List.ofFn d=w := by
    apply List.ext_getElem
    · simp [hw]
    · intro i hi hj
      simp only [List.getElem_ofFn,d]
  have H := hnull d p hp
  rw [hd,bnc0903_foldr_word] at H
  change |wordPartial (centreTriangle t (t+δ))
    (List.replicate a true ++ List.replicate b false) (toNullField f) p| ≤ _ at H
  rw [bnc0903_canonical_word] at H
  apply H.trans
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hab) hK

/-- Graph node BNC09-03, full uniform KL2:
the landed ball gives the complete source sum of C² scalar/lapse and C³
radius norms with the advertised uniform bound 16(M+1). -/
theorem bnc0903_sigma_fullNorm {Λ M t δ : ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    (hδ14 : δ ≤ delta14' M) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t (t+δ)))
    (hMF : 4*(1+|Λ|+fC2Norm t δ F^2) ≤ M)
    {X : Triple} (hX : X ∈ classUJ Λ F t δ) :
    Inv.fieldCkNorm 2 (centreTriangle t (t+δ)) (toNullField X.2.2)+
      Inv.fieldCkNorm 2 (centreTriangle t (t+δ)) (toNullField X.2.1)+
      Inv.fieldCkNorm 3 (centreTriangle t (t+δ)) (toNullField X.1) ≤ 16*(M+1) := by
  have hM : 4 ≤ M := by nlinarith [abs_nonneg Λ,sq_nonneg (fC2Norm t δ F)]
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
  obtain ⟨nr,_,_⟩ := Loc4Inv163.lowOrder_of_ball hδ hΛ hf2 hMF hsmall hB
  have nrn := Loc4Inv163.ckNorm_le (isCompact_deltaJ t δ) (uniqueDiffOn_deltaJ t hδ)
    hX.1 (by linarith : 0 ≤ M+1) nr
  have nrr := bnc0903_null_ckNorm hδ (by linarith : 0 ≤ M+1) 3 hX.1 nrn
  have nn := bnc0903_sigma_c2Norm hΛ hδ hδ14 hF hMF hX
  norm_num only [Nat.cast_ofNat,pow_succ,pow_zero] at nrr
  linarith [nn.1,nn.2]

end CriticalCollapse.B03265
