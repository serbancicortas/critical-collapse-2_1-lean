module

public import CriticalCollapse.Proofs.Cext206.TopWords
public import CriticalCollapse.Proofs.Cext206.Normalized

@[expose] public section
namespace CriticalCollapse.Cext206
open Set CentreExt CextO CextO2 CtxGs187 Ctx202 Loc4 Loc4b DoubleNull BdBondi ZClass
open scoped ENNReal

/-- Graph node CTX-GC(d), actual third gauge jet: third model radius β-Hölder jets give the β-Hölder third
derivative of every actual local centre-normalizing gauge. The source
f''=2 r_vv identity is differentiated along the closed centre interval,
with domain restriction justified before differentiation. -/
theorem ctxGc_localGauge_third_holder {Λ R a K c ℓ β : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle c (c+ℓ) ⊆ lowerRegion a D)
    (hβ : 0 ≤ β)
    (hH : c3xHolderDerivativeSize 3 β (centreTriangle c (c+ℓ)) r < ⊤) :
    holderSemi1 β (Icc c (c+ℓ))
      (iteratedDerivWithin 3 (coneGauge r c ℓ) (Icc c (c+ℓ))) < ⊤ := by
  let Q := centreTriangle c (c+ℓ)
  let I := Icc c (c+ℓ)
  let f := coneGauge r c ℓ
  have hcb : c < c+ℓ := by linarith
  have hQ := uniqueDiffOn_centreTriangle hcb
  have hI := uniqueDiffOn_Icc hcb
  have hQD : Q ⊆ D := fun p hp => (hsub hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  have hr : ContDiffOn ℝ 3 r Q := hs.2.2.2.1.mono hQD
  have hmap : ∀ t ∈ I, ((t,t) : ℝ × ℝ) ∈ Q := fun t ht => ⟨ht.1,le_rfl,ht.2⟩
  have hj := ctxPersStep0_localGauge_jets hdev hb hcb hsub
  have hsecond : ∀ t ∈ I, iteratedDerivWithin 2 f I t = 2*partialV Q (partialV Q r) (t,t) := by
    intro t ht
    have he := (hj.2.2.2 t ht).1
    change derivWithin (derivWithin f I) I t = 2*partialV D (partialV D r) (t,t) at he
    have evv : partialV Q (partialV Q r) (t,t) = partialV D (partialV D r) (t,t) := by
      have hh := secondPartials_subset hQD hQ hs.2.1 (hs.2.2.2.1.of_le (by norm_num)) 2 (hmap t ht)
      change partialV Q (partialV Q r) (t,t) = partialV D (partialV D r) (t,t) at hh
      exact hh
    rw [← evv] at he
    simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using he
  have hVV : ContDiffOn ℝ 1 (partialV Q (partialV Q r)) Q :=
    contDiffOn_partialV (n := 1) (contDiffOn_partialV (n := 2) hr hQ) hQ
  have hthird : ∀ t ∈ I, iteratedDerivWithin 3 f I t =
      2*(partialU Q (partialV Q (partialV Q r)) (t,t)+partialV Q (partialV Q (partialV Q r)) (t,t)) := by
    intro t ht
    have hdiag : HasDerivWithinAt (fun s : ℝ => ((s,s) : ℝ × ℝ)) (1,1) I t := by
      simpa using ((hasDerivAt_id t).prodMk (hasDerivAt_id t)).hasDerivWithinAt
    have hd := (hVV.differentiableOn (by norm_num) _ (hmap t ht)).hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ => (s,s)) t hdiag hmap
    have hd' : HasDerivWithinAt (fun s => 2*partialV Q (partialV Q r) (s,s))
        (2*(partialU Q (partialV Q (partialV Q r)) (t,t)+partialV Q (partialV Q (partialV Q r)) (t,t))) I t := by
      convert hd.const_mul 2 using 1
      · rfl
      · rw [clm_apply_pair]
        simp only [one_mul,partialU,partialV]
    rw [iteratedDerivWithin_succ]
    exact (hd'.congr (fun s hs => hsecond s hs) (hsecond t ht)).derivWithin (hI t ht)
  have h1 : holderSemi β Q (partialU Q (partialV Q (partialV Q r))) < ⊤ := by
    have hh := (le_iSup (fun d : Fin 3 → Bool => holderSemi β Q
      ((List.ofFn d).foldr (fun b g => pd Q b g) r)) ![true,false,false]).trans_lt hH
    simpa [List.ofFn_succ,pd] using hh
  have h2 : holderSemi β Q (partialV Q (partialV Q (partialV Q r))) < ⊤ := by
    have hh := (le_iSup (fun d : Fin 3 → Bool => holderSemi β Q
      ((List.ofFn d).foldr (fun b g => pd Q b g) r)) ![false,false,false]).trans_lt hH
    simpa [List.ofFn_succ,pd] using hh
  let A := (holderSemi β Q (partialU Q (partialV Q (partialV Q r)))).toReal
  let B := (holderSemi β Q (partialV Q (partialV Q (partialV Q r)))).toReal
  apply lt_of_le_of_lt (b := ENNReal.ofReal (2*(A+B)*2^β)) _ ENNReal.ofReal_lt_top
  apply holderSemi1_le_of_pair_bound
  intro x hx y hy hxy
  rw [hthird x hx,hthird y hy]
  have hdist : zDist (x,x) (y,y) ≤ 2*|x-y| := by
    have hh := zDist_le_twice_dist (x,x) (y,y)
    simpa only [Prod.dist_eq,max_self,Real.dist_eq] using hh
  have hp := Real.rpow_le_rpow (zDist_nonneg _ _) hdist hβ
  rw [Real.mul_rpow (by norm_num) (abs_nonneg _)] at hp
  have hv1 := abs_sub_le_holderSemi h1.ne (hmap x hx) (hmap y hy)
  have hv2 := abs_sub_le_holderSemi h2.ne (hmap x hx) (hmap y hy)
  have hv1' := hv1.trans (mul_le_mul_of_nonneg_left hp ENNReal.toReal_nonneg)
  have hv2' := hv2.trans (mul_le_mul_of_nonneg_left hp ENNReal.toReal_nonneg)
  rw [show 2*(_+_)-2*(_+_) = 2*((partialU Q (partialV Q (partialV Q r)) (x,x)-
      partialU Q (partialV Q (partialV Q r)) (y,y))+(partialV Q (partialV Q (partialV Q r)) (x,x)-
      partialV Q (partialV Q (partialV Q r)) (y,y))) by ring,abs_mul,show |(2:ℝ)|=2 by norm_num]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
  dsimp [A,B]
  nlinarith [hv1',hv2']

end CriticalCollapse.Cext206
