module

public import CriticalCollapse.Proofs.P51x289.Mix
public import CriticalCollapse.Proofs.Cm232.Commutation

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P5IMP-DA2, integral step (P51-P52-IMPROVE L207–209):
the rectangular fundamental theorem with within-interval derivatives,
including a point on either data edge. -/
theorem rectangle_increment {a b T u V : ℝ} {f du g : ℝ × ℝ → ℝ}
    (hu : u ∈ Icc a b) (hV : V ∈ Icc 0 T)
    (hdu : ContinuousOn du (Icc a b ×ˢ Icc 0 T))
    (hg : ContinuousOn g (Icc a b ×ˢ Icc 0 T))
    (hf : ∀ v ∈ Icc 0 T, ∀ s ∈ Icc a b,
      HasDerivWithinAt (fun x => f (x,v)) (du (s,v)) (Icc a b) s)
    (hd : ∀ s ∈ Icc a b, ∀ v ∈ Icc 0 T,
      HasDerivWithinAt (fun y => du (s,y)) (g (s,v)) (Icc 0 T) v) :
    f (u,V)-f (u,0) = f (b,V)-f (b,0)-∫ s in u..b, ∫ v in 0..V, g (s,v) := by
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hV.1.trans hV.2⟩
  have hinner (s : ℝ) (hs : s ∈ Icc u b) :
      (∫ v in 0..V, g (s,v)) = du (s,V)-du (s,0) := by
    have hsB : s ∈ Icc a b := ⟨hu.1.trans hs.1,hs.2⟩
    have hmap : MapsTo (fun v => (s,v)) (Icc 0 V) (Icc a b ×ˢ Icc 0 T) :=
      fun v hv => ⟨hsB,hv.1,hv.2.trans hV.2⟩
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hV.1
      (hdu.comp (continuous_const.prodMk continuous_id).continuousOn hmap)
    · intro v hv
      exact ((hd s hsB v ⟨hv.1.le,hv.2.le.trans hV.2⟩).mono
        (Icc_subset_Icc le_rfl hV.2)).hasDerivAt (Icc_mem_nhds hv.1 hv.2)
    · exact (hg.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hV.1
  have hmap (v : ℝ) (hv : v ∈ Icc 0 T) :
      MapsTo (fun s => (s,v)) (Icc u b) (Icc a b ×ˢ Icc 0 T) :=
    fun s hs => ⟨⟨hu.1.trans hs.1,hs.2⟩,hv⟩
  have hfc : ContinuousOn (fun s => f (s,V)-f (s,0)) (Icc u b) := by
    apply ContinuousOn.sub
    · have hh : ContinuousOn (fun s => f (s,V)) (Icc a b) := fun s hs => (hf V hV s hs).continuousWithinAt
      exact hh.mono (Icc_subset_Icc hu.1 le_rfl)
    · have hh : ContinuousOn (fun s => f (s,0)) (Icc a b) := fun s hs => (hf 0 h0 s hs).continuousWithinAt
      exact hh.mono (Icc_subset_Icc hu.1 le_rfl)
  have hi : (∫ s in u..b, du (s,V)-du (s,0)) =
      (f (b,V)-f (b,0))-(f (u,V)-f (u,0)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.2 hfc
    · intro s hs
      exact (((hf V hV s ⟨hu.1.trans hs.1.le,hs.2.le⟩).sub
        (hf 0 h0 s ⟨hu.1.trans hs.1.le,hs.2.le⟩)).mono
          (Icc_subset_Icc hu.1 le_rfl)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    · exact ((hdu.comp (continuous_id.prodMk continuous_const).continuousOn (hmap V hV)).sub
        (hdu.comp (continuous_id.prodMk continuous_const).continuousOn (hmap 0 h0))).intervalIntegrable_of_Icc hu.2
  have he : (∫ s in u..b, ∫ v in 0..V, g (s,v)) =
      ∫ s in u..b, du (s,V)-du (s,0) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hu.2] at hs
    exact hinner s hs
  rw [he,hi]
  ring

/-- Graph node P5IMP-DA2, derivative step (P51-P52-IMPROVE L207–209):
the horizontal derivative of a low lapse jet has a continuous vertical
derivative equal to the commuted source, including the index k-1. -/
theorem lapse_rectangle_derivatives {a b T : ℝ} {k i : ℕ} {Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hab : a < b) (hT : 0 < T)
    (hs : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ω r φ)
    (hr : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < r p) (hi : i ≤ k-1)
    :
    let D := Icc a b ×ˢ Icc 0 T
    let l := fun p => Real.log (Ω p)
    ∃ du : ℝ × ℝ → ℝ,
      ContinuousOn du D ∧
      ContinuousOn ((partialV D)^[i] (Ode4.bn08LogSource Λ D Ω φ)) D ∧
      (∀ v ∈ Icc 0 T, ∀ s ∈ Icc a b,
        HasDerivWithinAt (fun x => ((partialV D)^[i] l) (x,v)) (du (s,v)) (Icc a b) s) ∧
      (∀ s ∈ Icc a b, ∀ v ∈ Icc 0 T,
        HasDerivWithinAt (fun y => du (s,y))
          (((partialV D)^[i] (Ode4.bn08LogSource Λ D Ω φ)) (s,v)) (Icc 0 T) v) := by
  dsimp only
  let D := Icc a b ×ˢ Icc 0 T
  let l := fun p => Real.log (Ω p)
  let X := Ode4.bn08LogSource Λ D Ω φ
  have hk := hs.1
  have hD := hs.2.1
  have hl : ContDiffOn ℝ k l D := hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  obtain ⟨_,hX,_,_,heX,_⟩ := Bnc04b.auxiliarySources hs hr
  have hIc : (Icc a b).Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
  have hJc : (Icc (0:ℝ) T).Nontrivial := ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  have hg : ContinuousOn ((partialV D)^[i] X) D :=
    (Calc.contDiffOn_iterate_partialV hD i 0 (hX.of_le (by exact_mod_cast (show 0+i ≤ k-1 by omega)))).continuousOn
  by_cases hi0 : i=0
  · subst i
    have hlu : ContDiffOn ℝ 1 (partialU D l) D :=
      Calc.contDiffOn_partialU hD (hl.of_le (by exact_mod_cast (show 1+1 ≤ k by omega)))
    refine ⟨partialU D l,hlu.continuousOn,hg,?_,?_⟩
    · intro v hv s hsu
      exact Calc.hasDerivWithinAt_slice_partialU hv
        (hl.differentiableOn (by norm_cast; omega) (s,v) ⟨hsu,hv⟩)
    · intro s hsu v hv
      have hd := Calc.hasDerivWithinAt_slice_partialV hsu
        (hlu.differentiableOn one_ne_zero (s,v) ⟨hsu,hv⟩)
      have he := Calc.iterate_partialV_partialU_comm hD
        (Cm232.product_subset_closure_interior ordConnected_Icc ordConnected_Icc hIc hJc)
        1 (hl.of_le (by exact_mod_cast (show 1+1 ≤ k by omega))) (x := (s,v)) ⟨hsu,hv⟩
      simp only [Function.iterate_one] at he
      rw [he,heX ⟨hsu,hv⟩] at hd
      exact hd
  · have hXi : ContDiffOn ℝ 1 ((partialV D)^[i-1] X) D :=
      Calc.contDiffOn_iterate_partialV hD (i-1) 1 (hX.of_le (by norm_cast; omega))
    refine ⟨((partialV D)^[i-1] X),hXi.continuousOn,hg,?_,?_⟩
    · intro v hv s hsu
      exact ((P51x289.p51e3Mix ordConnected_Icc ordConnected_Icc hIc hJc hs hr).1
        i (by omega) (by omega) (s,v) ⟨hsu,hv⟩).2
    · intro s hsu v hv
      have hd := Calc.hasDerivWithinAt_slice_partialV hsu
        (hXi.differentiableOn one_ne_zero (s,v) ⟨hsu,hv⟩)
      have he : partialV D ((partialV D)^[i-1] X) (s,v) = ((partialV D)^[i] X) (s,v) := by
        conv_rhs => rw [show i=i-1+1 by omega,Function.iterate_succ_apply']
      rw [he] at hd
      exact hd


/-- Graph node P5IMP-DA2, actual PDE identity
(P51-P52-IMPROVE L207–209): all low log-lapse jet increments are the
outgoing jet increment minus the double integral of the commuted lapse
source. The top permitted index is k-1 and no extra mixed regularity
assumption is introduced. -/
theorem lapse_rectangle_increment {a b T : ℝ} {k i : ℕ} {Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hab : a < b) (hT : 0 < T)
    (hs : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ω r φ)
    (hr : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < r p) (hi : i ≤ k-1)
    {u V : ℝ} (hu : u ∈ Icc a b) (hV : V ∈ Icc 0 T) :
    let D := Icc a b ×ˢ Icc 0 T
    let l := fun p => Real.log (Ω p)
    ((partialV D)^[i] l) (u,V)-((partialV D)^[i] l) (u,0) =
      ((partialV D)^[i] l) (b,V)-((partialV D)^[i] l) (b,0)-
        ∫ s in u..b, ∫ v in 0..V,
          ((partialV D)^[i] (Ode4.bn08LogSource Λ D Ω φ)) (s,v) := by
  dsimp only
  obtain ⟨du,hdu,hg,hf,hd⟩ := lapse_rectangle_derivatives hab hT hs hr hi
  exact rectangle_increment hu hV hdu hg hf hd

/-- Graph node P5IMP-DA2, actual difference identity
(P51-P52-IMPROVE L207–209): matching bottom log-lapse jets remove
both bottom terms from the difference of the rectangular identities.
The forcing is the difference of the actual lapse sources. -/
theorem lapse_difference_rectangle_increment {a b T : ℝ} {k i : ℕ} {Λ : ℝ}
    {Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ} (hab : a < b) (hT : 0 < T)
    (hsδ : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ωδ rδ φδ)
    (hsε : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ωε rε φε)
    (hrδ : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < rδ p)
    (hrε : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < rε p) (hi : i ≤ k-1)
    (hbottom : ∀ s ∈ Icc a b,
      ((partialV (Icc a b ×ˢ Icc 0 T))^[i] (fun p => Real.log (Ωδ p))) (s,0) =
      ((partialV (Icc a b ×ˢ Icc 0 T))^[i] (fun p => Real.log (Ωε p))) (s,0))
    {u V : ℝ} (hu : u ∈ Icc a b) (hV : V ∈ Icc 0 T) :
    let D := Icc a b ×ˢ Icc 0 T
    let Δℓ := fun p => Real.log (Ωδ p)-Real.log (Ωε p)
    let ΔX := fun p => Ode4.bn08LogSource Λ D Ωδ φδ p-Ode4.bn08LogSource Λ D Ωε φε p
    ((partialV D)^[i] Δℓ) (u,V) = ((partialV D)^[i] Δℓ) (b,V)-
      ∫ s in u..b, ∫ v in 0..V, ((partialV D)^[i] ΔX) (s,v) := by
  dsimp only
  let D := Icc a b ×ˢ Icc 0 T
  let lδ := fun p => Real.log (Ωδ p)
  let lε := fun p => Real.log (Ωε p)
  let Xδ := Ode4.bn08LogSource Λ D Ωδ φδ
  let Xε := Ode4.bn08LogSource Λ D Ωε φε
  obtain ⟨dδ,hdδ,hgδ,hfδ,hmδ⟩ := lapse_rectangle_derivatives hab hT hsδ hrδ hi
  obtain ⟨dε,hdε,hgε,hfε,hmε⟩ := lapse_rectangle_derivatives hab hT hsε hrε hi
  have hh := rectangle_increment
    (f := fun p => ((partialV D)^[i] lδ) p-((partialV D)^[i] lε) p)
    hu hV (hdδ.sub hdε) (hgδ.sub hgε)
    (fun v hv s hs => (hfδ v hv s hs).sub (hfε v hv s hs))
    (fun s hs v hv => (hmδ s hs v hv).sub (hmε s hs v hv))
  rw [hbottom u hu,hbottom b ⟨hab.le,le_rfl⟩,sub_self,sub_self,sub_zero,sub_zero] at hh
  have hD := hsδ.2.1
  have hk := hsδ.1
  have hlδ := hsδ.2.2.1.log (fun p hp => (hsδ.2.2.2.2.2.1 p hp).ne')
  have hlε := hsε.2.2.1.log (fun p hp => (hsε.2.2.2.2.2.1 p hp).ne')
  have hnormal : EqOn ((partialV D)^[i] (fun p => lδ p-lε p))
      (fun p => ((partialV D)^[i] lδ) p-((partialV D)^[i] lε) p) D :=
    Cm232.normal_sub hD i (hlδ.of_le (by norm_cast; omega)) (hlε.of_le (by norm_cast; omega))
  have hXδ := (Bnc04b.auxiliarySources hsδ hrδ).2.1
  have hXε := (Bnc04b.auxiliarySources hsε hrε).2.1
  have hsource : EqOn ((partialV D)^[i] (fun p => Xδ p-Xε p))
      (fun p => ((partialV D)^[i] Xδ) p-((partialV D)^[i] Xε) p) D :=
    Cm232.normal_sub hD i (hXδ.of_le (by exact_mod_cast hi)) (hXε.of_le (by exact_mod_cast hi))
  rw [hnormal ⟨hu,hV⟩,hnormal ⟨⟨hab.le,le_rfl⟩,hV⟩]
  apply hh.trans
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hu.2] at hs
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le hV.1] at hv
  exact (hsource ⟨⟨hu.1.trans hs.1,hs.2⟩,hv.1,hv.2.trans hV.2⟩).symm

/-- Graph node P5IMP-DA2, product-difference identity
(P51-P52-IMPROVE L209): the actual lapse-source difference splits
into the two scalar cross terms and the lapse difference. -/
theorem difference_lapse_source_identity {D : Set (ℝ × ℝ)} {k : ℕ} {Λ : ℝ}
    {Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ}
    (hsδ : IsDoubleNullSolution k Λ D Ωδ rδ φδ)
    (hsε : IsDoubleNullSolution k Λ D Ωε rε φε) {p : ℝ × ℝ} (hp : p ∈ D) :
    Ode4.bn08LogSource Λ D Ωδ φδ p-Ode4.bn08LogSource Λ D Ωε φε p =
      -(partialU D φδ p*partialV D (fun q => φδ q-φε q) p+
        partialU D (fun q => φδ q-φε q) p*partialV D φε p)+(Λ/2)*(Ωδ p-Ωε p) := by
  have hk := hsδ.1
  have hdδ := hsδ.2.2.2.2.1.differentiableOn (by norm_cast; omega) p hp
  have hdε := hsε.2.2.2.2.1.differentiableOn (by norm_cast; omega) p hp
  rw [DoubleNull.partialU_sub (hsδ.2.1 p hp) hdδ hdε,
    DoubleNull.partialV_sub (hsδ.2.1 p hp) hdδ hdε]
  dsimp only [Ode4.bn08LogSource]
  ring

end CriticalCollapse.ExtOwnerB
