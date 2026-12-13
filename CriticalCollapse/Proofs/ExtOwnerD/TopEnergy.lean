module

public import CriticalCollapse.Proofs.MiscBGA.Quotients
public import CriticalCollapse.Proofs.MiscBGA.QuotientQ4

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set Filter Topology MeasureTheory

/-- Graph node P52P-N, top-energy step:
a jointly continuous O(V) top field gives a jointly continuous normalized
energy with zero boundary values. Its quotient by V need not converge;
thus the outgoing assumption is exactly an O(V) bound, as in L1. -/
theorem p52pN_topEnergy_continuous {a b T C : ℝ} {g : ℝ × ℝ → ℝ}
    (hab : a ≤ b) (hT : 0 < T) (hC : 0 ≤ C)
    (hg : ContinuousOn g (Icc a b ×ˢ Icc 0 T))
    (hbound : ∀ p ∈ Icc a b ×ˢ Icc 0 T, |g p| ≤ C*p.2) :
    ∃ E : ℝ × ℝ → ℝ, Continuous E ∧
      (∀ p ∈ Icc a b ×ˢ Icc 0 T,
        E p=(∫ t in (0:ℝ)..p.2, (g (p.1,t))^2)/p.2^2) ∧
      (∀ u : ℝ, E (u,0)=0) ∧
      (∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 ≤ E p ∧ E p ≤ C^2*p.2/3) := by
  let K := Icc a b ×ˢ Icc 0 T
  let clip := fun p : ℝ × ℝ => (min b (max a p.1),min T (max 0 p.2))
  have hclip : ∀ p, clip p ∈ K := fun p =>
    ⟨⟨le_min hab (le_max_left _ _),min_le_left _ _⟩,
      ⟨le_min hT.le (le_max_left _ _),min_le_left _ _⟩⟩
  have hc : Continuous clip := by dsimp [clip]; fun_prop
  have hfix : ∀ p ∈ K, clip p=p := by
    intro p hp
    apply Prod.ext
    · dsimp only [clip]; rw [max_eq_right hp.1.1,min_eq_right hp.1.2]
    · dsimp only [clip]; rw [max_eq_right hp.2.1,min_eq_right hp.2.2]
  let G := g ∘ clip
  have hG : Continuous G := hg.comp_continuous hc hclip
  have hGeq : ∀ p ∈ K, G p=g p := by intro p hp; change g (clip p)=g p; rw [hfix p hp]
  let P := fun p : ℝ × ℝ => ∫ t in (0:ℝ)..p.2, (G (p.1,t))^2
  have hP : Continuous P := by
    have hh := intervalIntegral.continuous_parametric_primitive_of_continuous
      (μ := volume) (a₀ := (0:ℝ)) (f := fun u : ℝ => fun t : ℝ => (G (u,t))^2) (by fun_prop)
    exact hh.comp (continuous_fst.prodMk continuous_snd)
  let E₀ := fun p : ℝ × ℝ => P p/p.2^2
  have heq : ∀ p ∈ K, E₀ p=(∫ t in (0:ℝ)..p.2, (g (p.1,t))^2)/p.2^2 := by
    intro p hp
    dsimp only [E₀,P]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hp.2.1] at ht
    dsimp only
    rw [hGeq (p.1,t) ⟨hp.1,⟨ht.1,ht.2.trans hp.2.2⟩⟩]
  have hzero : ∀ p : ℝ × ℝ, p.2=0 → E₀ p=0 := by
    intro p hp
    dsimp [E₀]
    rw [hp]
    simp
  have hbnd : ∀ p ∈ K, 0 ≤ E₀ p ∧ E₀ p ≤ C^2*p.2/3 := by
    intro p hp
    by_cases hz : p.2=0
    · rw [hzero p hz,hz]
      simp
    have hV : 0 < p.2 := lt_of_le_of_ne hp.2.1 (Ne.symm hz)
    rw [heq p hp]
    constructor
    · exact div_nonneg (intervalIntegral.integral_nonneg hV.le (fun t ht => sq_nonneg _)) (sq_nonneg _)
    · apply MiscBGA.gtContN52_topEnergy_bound hV hC
      · exact hg.comp (by fun_prop : ContinuousOn (fun t : ℝ => (p.1,t)) (Icc 0 p.2))
          (fun t ht => ⟨hp.1,⟨ht.1,ht.2.trans hp.2.2⟩⟩)
      · intro t ht
        exact hbound (p.1,t) ⟨hp.1,⟨ht.1,ht.2.trans hp.2.2⟩⟩
  have hE₀ : ContinuousOn E₀ K := by
    intro p hp
    by_cases hz : p.2=0
    · change Tendsto E₀ (𝓝[K] p) (𝓝 (E₀ p))
      rw [hzero p hz]
      have hlim : Tendsto (fun q : ℝ × ℝ => C^2*q.2/3) (𝓝[K] p) (𝓝 0) := by
        have hh : Continuous (fun q : ℝ × ℝ => C^2*q.2/3) := by fun_prop
        have hh' : Tendsto (fun q : ℝ × ℝ => C^2*q.2/3) (𝓝[K] p) (𝓝 (C^2*p.2/3)) :=
          hh.continuousWithinAt
        simpa only [hz,mul_zero,zero_div] using hh'
      apply squeeze_zero' _ _ hlim
      · filter_upwards [self_mem_nhdsWithin] with q hq
        exact (hbnd q hq).1
      · filter_upwards [self_mem_nhdsWithin] with q hq
        exact (hbnd q hq).2
    · exact (hP.continuousAt.div ((continuous_snd.pow 2).continuousAt) (pow_ne_zero 2 hz)).continuousWithinAt
  let E := E₀ ∘ clip
  have hE : Continuous E := hE₀.comp_continuous hc hclip
  refine ⟨E,hE,?_,?_,?_⟩
  · intro p hp
    change E₀ (clip p)=_
    rw [hfix p hp]
    exact heq p hp
  · intro u
    apply hzero
    dsimp [clip]
    rw [max_self,min_eq_right hT.le]
  · intro p hp
    change 0 ≤ E₀ (clip p) ∧ E₀ (clip p) ≤ C^2*p.2/3
    rw [hfix p hp]
    exact hbnd p hp

end CriticalCollapse.ExtOwnerD
