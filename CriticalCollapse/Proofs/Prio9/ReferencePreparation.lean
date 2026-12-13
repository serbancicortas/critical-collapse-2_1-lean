module

public import CriticalCollapse.Proofs.LocexFrozen208.Final
public import CriticalCollapse.Proofs.Prio9.FiniteDatumExtension

@[expose] public section
namespace CriticalCollapse.Prio9
open Set Loc4 GtCt14 CentreExt SmallSet2.Unique

/-- Graph node BN-07, reference preparation: the
centre C2 norm decreases on any nondegenerate closed subinterval,
including a subinterval whose left endpoint changes. -/
theorem bn07_centreNorm_subset {b c d e : ℝ} (hbc : b < c) (hde : d < e)
    (hsub : Icc d e ⊆ Icc b c) {a : ℝ → ℝ}
    (ha : ContDiffOn ℝ 2 a (Icc b c)) :
    fC2Norm d (e-d) a ≤ fC2Norm b (c-b) a := by
  unfold fC2Norm
  have hfinite := Loc4Thm171.intervalCkNorm_ne_top (t₀ := b) (δ := c-b)
    (j := 2) (F := a) (by linarith : 0 < c-b) (by convert ha using 1; congr 1; ring)
  have he₁ : b+(c-b)=c := by ring
  have he₂ : d+(e-d)=e := by ring
  apply ENNReal.toReal_mono hfinite
  unfold Flat.flatIntervalCmNorm Flat.flatIntervalOrderSemi
  simp only [he₁,he₂]
  refine iSup_le fun k => le_iSup_of_le k (iSup_le fun x => iSup_le fun hx => ?_)
  refine le_iSup_of_le x (le_iSup_of_le (hsub hx) ?_)
  have hk : ContDiffOn ℝ k.1 a (Icc b c) := ha.of_le (by exact_mod_cast (by omega : k.1 ≤ 2))
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hde) (uniqueDiffOn_Icc hbc) hk hx]

/-- Graph node BN-07, actual reference preparation: a globally C4 representative supplies a C3
normalized reference on a positive two-sided triangle about the vertex,
with the quarter-radius lower bound. The reference is constructed using
the landed centre fixed point and finite-regularity upgrade. This helper
does not assume a solution or reference germ. -/
theorem bn07_referenceOfRepresentative {Λ c cap : ℝ} (hΛ : Λ < 0) (hcap : 0 < cap)
    {a : ℝ → ℝ} (ha : ContDiff ℝ 4 a) :
    ∃ η : ℝ, 0 < η ∧ η ≤ cap ∧ ∃ r ω φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (centreTriangle (c-η) (c+η))
        (fun p => Real.exp (ω p)) r φ ∧
      HasCenterData (centreTriangle (c-η) (c+η)) a
        (fun p => Real.exp (ω p)) r φ ∧
      (∀ p ∈ centreTriangle (c-η) (c+η), (p.2-p.1)/4 ≤ r p) := by
  let κ := max 1 (fC2Norm (c-cap) (2*cap) a)
  let M := 4*(1+|Λ|+κ^2)
  have hM : 4 ≤ M := by dsimp [M]; nlinarith [abs_nonneg Λ,sq_nonneg κ]
  have hMpos : 0 < M := by linarith
  have hδpos := (delta14_properties hM (le_refl (delta14 M))).1
  let s := min 1 (min (delta14 M) ((2*M)^(-(1/2:ℝ))))
  have hs : 0 < s := lt_min zero_lt_one
    (lt_min hδpos (Real.rpow_pos_of_pos (by positivity) _))
  let η := min cap s/4
  have hη : 0 < η := by dsimp [η]; positivity
  have hηcap : η ≤ cap := by
    have hh := min_le_left cap s
    dsimp [η]; linarith [lt_min hcap hs]
  have hsmall : 2*η ≤ min 1 (min (delta14 M) ((2*M)^(-(1/2:ℝ)))) := by
    have hh := min_le_right cap s
    change 2*(min cap s/4) ≤ s
    linarith [lt_min hcap hs]
  have hnorm : fC2Norm (c-η) (2*η) a ≤ fC2Norm (c-cap) (2*cap) a := by
    convert bn07_centreNorm_subset (by linarith : c-cap < c+cap)
      (by linarith : c-η < c+η)
      (show Icc (c-η) (c+η) ⊆ Icc (c-cap) (c+cap) from
        fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩)
      (ha.of_le (by norm_num)).contDiffOn using 1 <;> congr 1 <;> ring
  have hκ : max 1 (fC2Norm (c-η) (2*η) a) ≤ κ := max_le_max le_rfl hnorm
  obtain ⟨X,hX,_,cr,cw,cp⟩ := Smr207.ggSmr_sigma (m := 3) (by norm_num) hΛ
    (by positivity : 0 < 2*η) hκ (le_refl M) hsmall ha.contDiffOn
  let T := centreTriangle (c-η) (c+η)
  have he : c-η+2*η=c+η := by ring
  have hn {k : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ k f (deltaJ (c-η) (2*η))) :
      ContDiffOn ℝ k (toNullField f) T := by
    simpa only [he] using gtCt14Uniqueness_nullRegular hf
  have hd : HasCenterData T a (fun p => Real.exp (toNullField X.2.1 p))
      (toNullField X.1) (toNullField X.2.2) := by
    have hh := LocexFrozen208.hasCenterData_of_classUJ hΛ
      (by positivity : 0 < 2*η) hX (fun t _ => ha.differentiable (by norm_num) t)
    rw [he] at hh
    have hte : centerTriangle (c-η) (c+η) = T := rfl
    rwa [hte] at hh
  have hW := gtCt14_waveSystem hΛ (by positivity : 0 < 2*η) hX
  have hcd := LocexFrozen208.nullCentreData (by positivity : 0 < 2*η) hX
  obtain ⟨_,_,hs2⟩ := LocexLean.localExistenceAtCenter_constraintsPropagationReduction
    (by linarith : c-η < c-η+2*η) hW hcd
  rw [he] at hs2
  have sol : IsDoubleNullSolution 3 Λ T (fun p => Real.exp (toNullField X.2.1 p))
      (toNullField X.1) (toNullField X.2.2) :=
    ⟨by norm_num,hs2.2.1,(hn cw).exp,hn cr,hn cp,hs2.2.2.2.2.2.1,hs2.2.2.2.2.2.2⟩
  refine ⟨η,hη,hηcap,toNullField X.1,toNullField X.2.1,toNullField X.2.2,sol,hd,?_⟩
  have half := LocPos.locexPos (a := c-η) (b := c+η) (Λ := Λ)
    (sol.2.2.2.1.of_le (by norm_num)) hΛ.le sol.2.2.1.continuousOn
    (fun p hp => (sol.2.2.2.2.2.1 p hp).le)
    (fun p hp => (sol.2.2.2.2.2.2 p hp).2.1)
    (fun t ht => (hd.1 (t,t) ⟨ht.1,le_rfl,ht.2⟩).2.2 rfl)
    (fun t ht => (hd.2 (t,t) ⟨ht.1,le_rfl,ht.2⟩ rfl).1)
  intro p hp
  have hh := (half p hp).2.1
  linarith [hp.2.1]

end CriticalCollapse.Prio9
