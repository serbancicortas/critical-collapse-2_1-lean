module

public import CriticalCollapse.Proofs.Pers251.Restriction
public import CriticalCollapse.Proofs.Gc217.ConeSecond

@[expose] public section
namespace CriticalCollapse.Pers259
open Set CentreExt CextO CextO2 DoubleNull ZClass
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-open, O1: second derivatives
on a closed outgoing cone segment agree with the pure within-domain v partials. -/
theorem secondWithin_verticalTrace {D : Set (ℝ × ℝ)} {I : Set ℝ}
    {f : ℝ × ℝ → ℝ} {u : ℝ} (hD : UniqueDiffOn ℝ D) (hI : UniqueDiffOn ℝ I)
    (hf : ContDiffOn ℝ 2 f D) (hmap : ∀ x ∈ I, (u,x) ∈ D) {x : ℝ} (hx : x ∈ I) :
    iteratedDerivWithin 2 (fun v => f (u,v)) I x = partialV D (partialV D f) (u,x) := by
  have hd : ∀ s ∈ I, HasDerivWithinAt (fun v => f (u,v)) (partialV D f (u,s)) I s :=
    fun s hs => Gc217.hasDerivWithinAt_cone_line
      (hf.differentiableOn (by norm_num) _ (hmap s hs)) hmap
  have he : EqOn (derivWithin (fun v => f (u,v)) I) (fun v => partialV D f (u,v)) I :=
    fun s hs => (hd s hs).derivWithin (hI s hs)
  have hpf := (contDiffOn_partialV (n := 1) hf hD).differentiableOn (by norm_num)
  have hdd := Gc217.hasDerivWithinAt_cone_line (hpf _ (hmap x hx)) hmap
  simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using
    (hdd.congr he (he hx)).derivWithin (hI x hx)

/-- Graph node GT-CT-PERS-L#J-open, O3: third derivatives
on a closed outgoing cone segment agree with the pure within-domain v partials. -/
theorem thirdWithin_verticalTrace {D : Set (ℝ × ℝ)} {I : Set ℝ}
    {f : ℝ × ℝ → ℝ} {u : ℝ} (hD : UniqueDiffOn ℝ D) (hI : UniqueDiffOn ℝ I)
    (hf : ContDiffOn ℝ 3 f D) (hmap : ∀ x ∈ I, (u,x) ∈ D) {x : ℝ} (hx : x ∈ I) :
    iteratedDerivWithin 3 (fun v => f (u,v)) I x = partialV D (partialV D (partialV D f)) (u,x) := by
  have h2 : EqOn (iteratedDerivWithin 2 (fun v => f (u,v)) I)
      (fun v => partialV D (partialV D f) (u,v)) I :=
    fun s hs => secondWithin_verticalTrace hD hI (hf.of_le (by norm_num)) hmap hs
  have hc : ContDiffOn ℝ 1 (partialV D (partialV D f)) D :=
    contDiffOn_partialV (n := 1) (contDiffOn_partialV (n := 2) hf hD) hD
  have hd := Gc217.hasDerivWithinAt_cone_line (hc.differentiableOn (by norm_num) _ (hmap x hx)) hmap
  rw [iteratedDerivWithin_succ]
  exact (hd.congr h2 (h2 hx)).derivWithin (hI x hx)

/-- Graph node GT-CT-PERS-L#J-open, O1/O3: along
an outgoing cone the source Euclidean rho-t distance is at most the parameter distance. -/
theorem rhoTMap_vertical_distance (u x y : ℝ) :
    zDist (rhoTMap (u,x)) (rhoTMap (u,y)) ≤ |x-y| := by
  have he : zDist (rhoTMap (u,x)) (rhoTMap (u,y))^2 = (x-y)^2/2 := by
    rw [zDist_sq]
    simp only [rhoTMap]
    ring
  nlinarith [zDist_nonneg (rhoTMap (u,x)) (rhoTMap (u,y)),abs_nonneg (x-y),sq_abs (x-y)]

/-- Graph node GT-CT-PERS-L#J-open, O1: canonical
second-partial Hölder bounds restrict to the actual outgoing cone trace. -/
theorem vertical_second_holder_of_canonical {D A : Set (ℝ × ℝ)} {I : Set ℝ}
    {f : ℝ × ℝ → ℝ} {u γ C : ℝ}
    (hD : UniqueDiffOn ℝ D) (hint : D ⊆ closure (interior D)) (hI : UniqueDiffOn ℝ I)
    (hf : ContDiffOn ℝ 2 f D) (hmap : ∀ x ∈ I, (u,x) ∈ D)
    (hA : ∀ x ∈ I, rhoTMap (u,x) ∈ A) (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (hHolder : ∀ i : Fin 3, holderSemi γ A (secondPartials (rhoTDomain D) (pullbackRhoT f) i) ≤ ENNReal.ofReal C) :
    holderSemi1 γ I (iteratedDerivWithin 2 (fun v => f (u,v)) I) ≤ ENNReal.ofReal C := by
  apply holderSemi1_le_of_pair_bound
  intro x hx y hy _
  rw [secondWithin_verticalTrace hD hI hf hmap hx,secondWithin_verticalTrace hD hI hf hmap hy]
  apply (null_second_pair_bound hD hint hf (hmap x hx) (hmap y hy) ?_).2
  intro i
  have hfin := ((hHolder i).trans_lt ENNReal.ofReal_lt_top).ne
  have hreal := ENNReal.toReal_le_of_le_ofReal hC (hHolder i)
  exact (abs_sub_le_holderSemi hfin (hA x hx) (hA y hy)).trans
    (mul_le_mul hreal (Real.rpow_le_rpow (zDist_nonneg _ _) (rhoTMap_vertical_distance u x y) hγ)
      (Real.rpow_nonneg (zDist_nonneg _ _) _) hC)

/-- Graph node GT-CT-PERS-L#J-open, O3: canonical
third-partial Hölder bounds restrict to the actual outgoing cone radius trace. -/
theorem vertical_third_holder_of_canonical {D A : Set (ℝ × ℝ)} {I : Set ℝ}
    {f : ℝ × ℝ → ℝ} {u γ C : ℝ}
    (hD : UniqueDiffOn ℝ D) (hint : D ⊆ closure (interior D)) (hI : UniqueDiffOn ℝ I)
    (hf : ContDiffOn ℝ 3 f D) (hmap : ∀ x ∈ I, (u,x) ∈ D)
    (hA : ∀ x ∈ I, rhoTMap (u,x) ∈ A) (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (hHolder : ∀ i : Fin 4, holderSemi γ A (thirdPartials (rhoTDomain D) (pullbackRhoT f) i) ≤ ENNReal.ofReal C) :
    holderSemi1 γ I (iteratedDerivWithin 3 (fun v => f (u,v)) I) ≤ ENNReal.ofReal C := by
  apply holderSemi1_le_of_pair_bound
  intro x hx y hy _
  rw [thirdWithin_verticalTrace hD hI hf hmap hx,thirdWithin_verticalTrace hD hI hf hmap hy]
  apply (null_third_pair_bound hD hint hf (hmap x hx) (hmap y hy) ?_).2
  intro i
  have hfin := ((hHolder i).trans_lt ENNReal.ofReal_lt_top).ne
  have hreal := ENNReal.toReal_le_of_le_ofReal hC (hHolder i)
  exact (abs_sub_le_holderSemi hfin (hA x hx) (hA y hy)).trans
    (mul_le_mul hreal (Real.rpow_le_rpow (zDist_nonneg _ _) (rhoTMap_vertical_distance u x y) hγ)
      (Real.rpow_nonneg (zDist_nonneg _ _) _) hC)


/-- Graph node GT-CT-PERS-L#J-open, O1: finite top₂
on a domain separated from the centre gives an alpha-Hölder scalar cone trace. -/
theorem vertical_scalar_holder_of_topTwo {D : Set (ℝ × ℝ)} {I : Set ℝ}
    {ω r f : ℝ × ℝ → ℝ} {u α ρ₀ : ℝ}
    (hD : UniqueDiffOn ℝ D) (hint : D ⊆ closure (interior D)) (hI : UniqueDiffOn ℝ I)
    (hf : ContDiffOn ℝ 2 f D) (hmap : ∀ x ∈ I, (u,x) ∈ D)
    (hα : 0 ≤ α ∧ α ≤ 1) (hρ₀ : 0 < ρ₀)
    (hρ : ∀ p ∈ rhoTDomain D, ρ₀ ≤ p.1)
    (hfin : topTwo α (rhoTDomain D) ω r (pullbackRhoT f) < ⊤) :
    holderSemi1 α I (iteratedDerivWithin 2 (fun v => f (u,v)) I) < ⊤ := by
  let C := (topTwo α (rhoTDomain D) ω r (pullbackRhoT f)).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hTop : topTwo α (rhoTDomain D) ω r (pullbackRhoT f) ≤ ENNReal.ofReal C :=
    le_of_eq (ENNReal.ofReal_toReal hfin.ne).symm
  have hB : 0 ≤ (ρ₀^(-(1/2:ℝ))+4*ρ₀^(-α))*C := by positivity
  apply (vertical_second_holder_of_canonical (A := rhoTDomain D) hD hint hI hf hmap
    (fun x hx => by change rhoTInv (rhoTMap (u,x)) ∈ D; rw [rhoTInv_rhoTMap]; exact hmap x hx)
    hα.1 hB ?_).trans_lt ENNReal.ofReal_lt_top
  intro i
  exact topTwo_scalar_holder_away (Subset.refl _) hρ₀ hα.1 hα.2 hρ hC hTop i

end CriticalCollapse.Pers259
