module

public import CriticalCollapse.Proofs.ExtOwnerA.MixedIntegral
public import CriticalCollapse.Proofs.ExtOwnerB.LapsePrimitives

/- The first-order argument from Prio15 is reproduced here so this development
   can use it directly. -/

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set MeasureTheory

/-- Graph node P53G-CONV, analytic first-order step
: the actual log-lapse difference has its
C(k-1) PDE source, with the frozen within-domain mixed derivative. -/
theorem p53gConv_logDifference_source {k : ℕ} {a b T Λ : ℝ}
    {Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ}
    (hsδ : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ωδ rδ φδ)
    (hsε : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ωε rε φε)
    (hrδ : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < rδ p)
    (hrε : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < rε p) :
    let D := Icc a b ×ˢ Icc 0 T
    let L := fun p => Real.log (Ωδ p)-Real.log (Ωε p)
    let H := fun p => Ode4.bn08LogSource Λ D Ωδ φδ p-
      Ode4.bn08LogSource Λ D Ωε φε p
    ContDiffOn ℝ k L D ∧ ContDiffOn ℝ (k-1:ℕ) H D ∧
      EqOn (partialU D (partialV D L)) H D := by
  dsimp only
  let D := Icc a b ×ˢ Icc 0 T
  let lδ := fun p => Real.log (Ωδ p)
  let lε := fun p => Real.log (Ωε p)
  have hδ : ContDiffOn ℝ k lδ D := hsδ.2.2.1.log
    (fun p hp => (hsδ.2.2.2.2.2.1 p hp).ne')
  have hε : ContDiffOn ℝ k lε D := hsε.2.2.1.log
    (fun p hp => (hsε.2.2.2.2.2.1 p hp).ne')
  have sδ := Bnc04b.auxiliarySources hsδ hrδ
  have sε := Bnc04b.auxiliarySources hsε hrε
  refine ⟨hδ.sub hε,sδ.2.1.sub sε.2.1,?_⟩
  have hdδ := (Calc.contDiffOn_partialV hsδ.2.1
    (hδ.of_le (by exact_mod_cast hsδ.1))).differentiableOn one_ne_zero
  have hdε := (Calc.contDiffOn_partialV hsε.2.1
    (hε.of_le (by exact_mod_cast hsε.1))).differentiableOn one_ne_zero
  have he : EqOn (partialV D (fun p => lδ p-lε p))
      (fun p => partialV D lδ p-partialV D lε p) D := by
    intro p hp
    exact DoubleNull.partialV_sub (hsδ.2.1 p hp)
      (hδ.differentiableOn (by exact_mod_cast (show k ≠ 0 by have := hsδ.1; omega)) p hp)
      (hε.differentiableOn (by exact_mod_cast (show k ≠ 0 by have := hsε.1; omega)) p hp)
  intro p hp
  rw [Calc.partialU_congr he hp,DoubleNull.partialU_sub (hsδ.2.1 p hp)
    (hdδ p hp) (hdε p hp),sδ.2.2.2.2.1 hp,sε.2.2.2.2.1 hp]

/-- Graph node P53G-CONV, analytic first-order step
: common incoming log-lapse data and the actual
PDE imply the first pure-u Cauchy estimate. The source identity, its
V integral and the equality of the incoming u derivatives are proved
internally. A and B are analytic bounds, not named predecessor inputs. -/
theorem p53gConv_logDifference_partialU_bound
    {k : ℕ} {a b T Λ A B ρ : ℝ}
    {Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ}
    (hab : a < b) (hT : 0 < T) (hA : 0 ≤ A) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hsδ : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ωδ rδ φδ)
    (hsε : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ωε rε φε)
    (hrδ : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < rδ p)
    (hrε : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < rε p)
    (hedge : ∀ u ∈ Icc a b, Ωδ (u,0) = Ωε (u,0))
    (habs : ∀ p ∈ Icc a b ×ˢ Icc 0 T,
      |partialU (Icc a b ×ˢ Icc 0 T) φδ p| ≤ A ∧
      |partialV (Icc a b ×ˢ Icc 0 T) φε p| ≤ A)
    (hdiff : ∀ p ∈ Icc a b ×ˢ Icc 0 T,
      |partialV (Icc a b ×ˢ Icc 0 T) (fun q => φδ q-φε q) p| ≤ B*ρ ∧
      |partialU (Icc a b ×ˢ Icc 0 T) (fun q => φδ q-φε q) p| ≤ B*ρ ∧
      |Ωδ p-Ωε p| ≤ B*ρ) :
    ∀ p ∈ Icc a b ×ˢ Icc 0 T,
      |partialU (Icc a b ×ˢ Icc 0 T)
        (fun q => Real.log (Ωδ q)-Real.log (Ωε q)) p| ≤
          (B*(2*A+|Λ|/2)*T)*ρ := by
  let D := Icc a b ×ˢ Icc 0 T
  let L := fun p => Real.log (Ωδ p)-Real.log (Ωε p)
  let H := fun p => Ode4.bn08LogSource Λ D Ωδ φδ p-
    Ode4.bn08LogSource Λ D Ωε φε p
  obtain ⟨hL,hH,heH⟩ := p53gConv_logDifference_source hsδ hsε hrδ hrε
  have hL1 : ContDiffOn ℝ 1 L D := hL.of_le (by exact_mod_cast (show 1 ≤ k by have := hsδ.1; omega))
  have hz (u : ℝ) (hu : u ∈ Icc a b) : partialU D L (u,0) = 0 := by
    have hzero : ∀ s ∈ Icc a b, L (s,0) = 0 := by
      intro s hs
      dsimp only [L]
      rw [hedge s hs,sub_self]
    have hd := Calc.hasDerivWithinAt_slice_partialU
      (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)
      (hL1.differentiableOn one_ne_zero (u,0) ⟨hu,le_rfl,hT.le⟩)
    have hd0 := (hasDerivWithinAt_const u (Icc a b) (0:ℝ)).congr hzero (hzero u hu)
    exact (hd.derivWithin (uniqueDiffOn_Icc hab u hu)).symm.trans
      (hd0.derivWithin (uniqueDiffOn_Icc hab u hu))
  have hbound : ∀ p ∈ D, |H p| ≤ (2*A+|Λ|/2)*B*ρ := by
    intro p hp
    dsimp only [H]
    rw [ExtOwnerB.difference_lapse_source_identity hsδ hsε hp]
    have ha := habs p hp
    have hb := hdiff p hp
    have hprod₁ := mul_le_mul ha.1 hb.1 (abs_nonneg _) hA
    have hprod₂ := mul_le_mul hb.2.1 ha.2 (abs_nonneg _) (by positivity : 0 ≤ B*ρ)
    have hprod₃ := mul_le_mul_of_nonneg_left hb.2.2 (by positivity : 0 ≤ |Λ|/2)
    have htriangle := abs_add_le
      (-(partialU D φδ p*partialV D (fun q => φδ q-φε q) p+
        partialU D (fun q => φδ q-φε q) p*partialV D φε p))
      ((Λ/2)*(Ωδ p-Ωε p))
    rw [abs_neg,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at htriangle
    have hinner := abs_add_le
      (partialU D φδ p*partialV D (fun q => φδ q-φε q) p)
      (partialU D (fun q => φδ q-φε q) p*partialV D φε p)
    rw [abs_mul,abs_mul] at hinner
    nlinarith
  intro p hp
  have hinc := ExtOwnerA.mixed_increment_of_source (i := 0) hab hT hsδ.1 hL hH heH
    (by have := hsδ.1; omega) hp.1 hp.2
  change partialU D L p-partialU D L (p.1,0) = ∫ t in 0..p.2, H (p.1,t) at hinc
  rw [hz p.1 hp.1,sub_zero] at hinc
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := p.2) (C := (2*A+|Λ|/2)*B*ρ)
    (f := fun t => H (p.1,t)) (by
      intro t ht
      rw [uIoc_of_le hp.2.1] at ht
      simpa only [Real.norm_eq_abs] using
        hbound (p.1,t) ⟨hp.1,ht.1.le,ht.2.trans hp.2.2⟩)
  rw [hinc]
  simp only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hp.2.1] at hint
  calc
    _ ≤ p.2*((2*A+|Λ|/2)*B*ρ) := by nlinarith only [hint]
    _ ≤ T*((2*A+|Λ|/2)*B*ρ) := mul_le_mul_of_nonneg_right hp.2.2 (by positivity)
    _ = _ := by ring

end CriticalCollapse.C3Fwd
