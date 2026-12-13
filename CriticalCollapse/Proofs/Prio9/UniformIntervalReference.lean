module

public import CriticalCollapse.Proofs.Prio9.ControlledDatumExtension
public import CriticalCollapse.Proofs.Prio9.IntervalReference
public import CriticalCollapse.Proofs.B03265.CornerReference

@[expose] public section
namespace CriticalCollapse.Prio9
open Set Loc4 Loc4b GtCt14 Bnc238 Gcc258 CentreExt B03265 SmallSet2.Unique GGGou2

/-- Graph node BN-07, norm assembly: the
low C2 norm and exact third word bounds control the entire C3 norm. -/
theorem bn07_ckNorm3_of_lowTop {D : Set (ℝ × ℝ)} (hc : IsCompact D)
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) {B T : ℝ} (hB : 0 ≤ B)
    (hn : Inv.fieldCkNorm 2 D f ≤ B)
    (ht : ∀ w : List Bool, w.length=3 → ∀ p ∈ D, |wordPartial D w f p| ≤ T) :
    Inv.fieldCkNorm 3 D f ≤ B+|T| := by
  have hb (w : List Bool) (hw : w.length ≤ 3) (p : ℝ × ℝ) (hp : p ∈ D) :
      |wordPartial D w f p| ≤ B+|T| := by
    by_cases h2 : w.length ≤ 2
    · exact ((bnc0903_word_le_ckNorm hc hD hcl (hf.of_le (by norm_num)) w h2 hp).trans hn).trans
        (le_add_of_nonneg_right (abs_nonneg T))
    · exact (ht w (by omega) p hp).trans (by linarith [le_abs_self T])
  apply bnc0903_c3Norm_bound hD hcl hf (by positivity)
  intro p hp
  simpa only [wordPartial] using And.intro (hb [] (by decide) p hp)
    ⟨hb [true] (by decide) p hp,hb [false] (by decide) p hp,
      hb [true,true] (by decide) p hp,hb [true,false] (by decide) p hp,
      hb [false,false] (by decide) p hp,hb [true,true,true] (by decide) p hp,
      hb [true,true,false] (by decide) p hp,hb [true,false,false] (by decide) p hp,
      hb [false,false,false] (by decide) p hp⟩

/-- Graph node BN-07, uniform original-datum reference
: choose a
positive width and BOTH reference norm controls from only the original
C3 datum bound, Lambda and interval cap. The coordinate, datum,
representative and reference fields are ALL quantified after those choices.
The constructed representative agrees on the whole original interval and
identifies its within-interval jets through order three. -/
theorem bn07_uniformIntervalReference {Λ L KA : ℝ}
    (hΛ : Λ < 0) (hL : 0 < L) (hKA : 0 ≤ KA) :
    ∃ η : ℝ, 0 < η ∧ η ≤ L ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ (c : ℝ) (a : ℝ → ℝ),
      ContDiffOn ℝ 3 a (Icc (c-L) c) → fC3Norm (c-L) L a ≤ KA →
    ∃ A : ℝ → ℝ, ContDiff ℝ 3 A ∧ EqOn A a (Icc (c-L) c) ∧
      (∀ j ≤ 3, ∀ t ∈ Icc (c-L) c,
        iteratedDerivWithin j a (Icc (c-L) c) t=iteratedDeriv j A t) ∧
    ∃ r w φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (centreTriangle (c-η) (c+η))
        (fun p => Real.exp (w p)) r φ ∧
      HasCenterData (centreTriangle (c-η) (c+η)) A
        (fun p => Real.exp (w p)) r φ ∧
      (∀ p ∈ centreTriangle (c-η) (c+η), (p.2-p.1)/4 ≤ r p) ∧
      Inv.fieldCkNorm 2 (centreTriangle (c-η) (c+η)) φ+
        Inv.fieldCkNorm 2 (centreTriangle (c-η) (c+η)) w ≤ K ∧
      Inv.fieldCkNorm 3 (centreTriangle (c-η) (c+η)) φ+
        Inv.fieldCkNorm 3 (centreTriangle (c-η) (c+η)) w ≤ K := by
  let B := KA*(1+2*L)^3
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let M := 4*(1+|Λ|+B^2)
  have hM : 4 ≤ M := by dsimp [M]; nlinarith [abs_nonneg Λ,sq_nonneg B]
  let η := min L (delta14' M/2)
  have hη : 0 < η := lt_min hL (by have := (Bnc255.bnc0900_constants hM).1; positivity)
  have hηL : η ≤ L := min_le_left _ _
  have hη14 : 2*η ≤ delta14' M := by
    have hh := min_le_right L (delta14' M/2)
    dsimp [η]; linarith
  let T := bncKL3 M B B
  let K := 8*(M+1)+2*|T|
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨η,hη,hηL,K,hK,?_⟩
  intro c a ha hn
  have he : c-L+L=c := by ring
  have hbound : ∀ j ≤ 3, ∀ t ∈ Icc (c-L) c,
      |iteratedDerivWithin j a (Icc (c-L) c) t| ≤ KA := by
    intro j hj t ht
    have hh := abs_iteratedDerivWithin_le_fC3Norm (t₀ := c-L) (F := a) (x := t) hL
      (by simpa only [he] using ha) hj
      (by simpa only [he] using ht)
    simpa only [he] using hh.trans hn
  obtain ⟨A,hA,eqA,bndA⟩ := bn07_controlledDatumExtension (d := c+L)
    (by linarith : c-L < c) (by linarith : c ≤ c+L) hKA 3 ha hbound
  have bnd : ∀ j ≤ 3, ∀ t ∈ Icc (c-η) (c+η), |iteratedDeriv j A t| ≤ B := by
    intro j hj t ht
    have hh := bndA j hj t ⟨by linarith [ht.1],by linarith [ht.2]⟩
    convert hh using 1
    dsimp [B]
    ring
  have endI : c-η+2*η=c+η := by ring
  have hF : ContDiffOn ℝ 3 A (Icc (c-η) (c-η+2*η)) := hA.contDiffOn
  have hjet (j : ℕ) (hj : j ≤ 3) (t : ℝ) (ht : t ∈ Icc (c-η) (c-η+2*η)) :
      |iteratedDerivWithin j A (Icc (c-η) (c-η+2*η)) t| ≤ B := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
      (hA.of_le (by exact_mod_cast hj)).contDiffAt ht]
    exact bnd j hj t (by simpa only [endI] using ht)
  have n2 : fC2Norm (c-η) (2*η) A ≤ B :=
    fC2Norm_le_of_pointwise hB (fun j hj t ht => hjet j (by omega) t ht)
  have n3 : fC3Norm (c-η) (2*η) A ≤ B := by
    unfold fC3Norm Flat.flatIntervalCmNorm Flat.flatIntervalOrderSemi
    apply ENNReal.toReal_le_of_le_ofReal hB
    exact iSup_le fun j => iSup_le fun t => iSup_le fun ht =>
      ENNReal.ofReal_le_ofReal (hjet j.1 (by omega) t ht)
  obtain ⟨X,hX,_,cf,cw,cr,sol⟩ := bnc0901S_exists_uniformData hΛ
    (by positivity : 0 < 2*η) hη14 hF n2
  have hd := LocexFrozen208.hasCenterData_of_classUJ hΛ (by positivity : 0 < 2*η)
    hX (fun t _ => hA.differentiable (by norm_num) t)
  have low := bnc0903_sigma_c2Norm hΛ (by positivity : 0 < 2*η) hη14 hF
    (show 4*(1+|Λ|+fC2Norm (c-η) (2*η) A^2) ≤ M by
      have hh := pow_le_pow_left₀ (fC2Norm_nonneg _ _ _) n2 2
      dsimp [M]; linarith) hX
  have top := bnc0901S_null_uniformData hΛ hB hB (by positivity : 0 < 2*η) hη14 hF n2 n3 hX
  have cφ := gtCt14Uniqueness_nullRegular cf
  have cω := gtCt14Uniqueness_nullRegular cw
  rw [endI] at sol hd low top cφ cω
  have nt {f : ℝ × ℝ → ℝ} (hreg : ContDiffOn ℝ 3 f (centreTriangle (c-η) (c+η)))
      (hlow : Inv.fieldCkNorm 2 (centreTriangle (c-η) (c+η)) f ≤ 4*(M+1))
      (htop : ∀ d : Fin 3 → Bool, ∀ p ∈ centreTriangle (c-η) (c+η),
        |((List.ofFn d).foldr (fun b g => pd (centreTriangle (c-η) (c+η)) b g) f) p| ≤ T) :
      Inv.fieldCkNorm 3 (centreTriangle (c-η) (c+η)) f ≤ 4*(M+1)+|T| := by
    apply bn07_ckNorm3_of_lowTop (LocPos.isCompact_centreTriangle _ _)
      sol.2.1 (fun p hp => mem_closure_interior_centreTriangle (by linarith) hp)
      hreg (by positivity) hlow
    intro w hw p hp
    let d : Fin 3 → Bool := fun i => w[i.val]'(by omega)
    have hew : List.ofFn d=w := by
      apply List.ext_getElem
      · simp [hw]
      · intro i hi hj
        simp only [List.getElem_ofFn,d]
    simpa only [hew,bnc0903_foldr_word] using htop d p hp
  have nf := nt cφ low.1 top.1
  have nw := nt cω low.2 top.2.1
  refine ⟨A,hA,eqA,?_,toNullField X.1,toNullField X.2.1,toNullField X.2.2,sol,hd,?_,?_,?_⟩
  · intro j hj t ht
    rw [iteratedDerivWithin_congr eqA.symm ht]
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
      (hA.of_le (by exact_mod_cast hj)).contDiffAt ht
  · have half := LocPos.locexPos (a := c-η) (b := c+η) (Λ := Λ)
      (sol.2.2.2.1.of_le (by norm_num)) hΛ.le sol.2.2.1.continuousOn
      (fun p hp => (sol.2.2.2.2.2.1 p hp).le)
      (fun p hp => (sol.2.2.2.2.2.2 p hp).2.1)
      (fun t ht => (hd.1 (t,t) ⟨ht.1,le_rfl,ht.2⟩).2.2 rfl)
      (fun t ht => (hd.2 (t,t) ⟨ht.1,le_rfl,ht.2⟩ rfl).1)
    intro p hp
    have hh := (half p hp).2.1
    linarith [hp.2.1]
  · dsimp [K]; linarith [low.1,low.2,abs_nonneg T]
  · dsimp [K]; linarith

end CriticalCollapse.Prio9
