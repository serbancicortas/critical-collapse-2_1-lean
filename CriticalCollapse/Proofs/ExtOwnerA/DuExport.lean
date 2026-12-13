module

public import CriticalCollapse.Proofs.ExtOwnerA.MixedIncrement
public import CriticalCollapse.Proofs.ExtOwnerA.PureIntegral
public import CriticalCollapse.Proofs.ExtOwnerA.LogRadius
public import CriticalCollapse.Proofs.ExtOwnerA.Low
public import CriticalCollapse.Proofs.ExtOwnerB.Edges

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set P5a288

/-- Graph node P:main-proposition-auxiliary-exterior-region#pointwise-du-phi
(source L2135–2144): the full mixed scalar increment from the source H3,
H4, H9, preliminary P2/P4 and full-rectangle A4. The actual auxiliary
carrier supplies all bottom jets and the PDE, including its highest mixed
source. The logarithmic coefficients, low scalar estimate, L1 top flux,
Gronwall and finite induction are derived inside the proof. -/
theorem mainPropositionAuxiliaryExteriorRegion_pointwiseDuPhi
    (n k : ℕ) (C_H C_PA C₄ : ℝ)
    (hCH : 0 ≤ C_H) (hPA : 0 ≤ C_PA) (hC₄ : 0 ≤ C₄) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Λ uIn ε T S : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ) (y : ℝ → ℝ),
    0 < ε → ε < -uIn → |uIn| ≤ 1 → 0 < T → T ≤ 1 → 0 < S →
    let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
    let w := Elem.b0c n^2+1
    IsDoubleNullSolution k Λ B Ω2 r φ →
    (∀ u ∈ Icc uIn (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV B)^[j] φ) (u,0)| ≤ C_H*|u|^((j:ℝ)*w)) →
    (∀ u ∈ Icc uIn (-ε), ∀ j ≤ k-1,
      |partialU B ((partialV B)^[j] φ) (u,0)| ≤ C_H*|u|^((j:ℝ)*w-1)) →
    (∀ u ∈ Icc uIn (-ε), ∀ j ≤ k-1,
      |partialU B ((partialV B)^[j] r) (u,0)| ≤ C_H*|u|^((j:ℝ)*w)) →
    ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) → y 0 = r (-ε,0) →
    derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε r 1 →
    ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S Ω2 r φ y,
    Icc uIn (-ε) ×ˢ Icc 0 T ⊆ m.domain →
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |u|/4 ≤ m.radius (u,V) ∧ m.radius (u,V) ≤ |u| ∧
      (∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V)| ≤ C_PA*|u|^(((i:ℝ)+1)*w+1) ∧
        |((partialV m.domain)^[i] m.radius) (u,V)-((partialV B)^[i] r) (u,0)| ≤
          C_PA*V*|u|^(((i:ℝ)+1)*w+1))) →
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |partialU m.domain m.radius (u,V)+1/2| ≤ C_PA*|u|^w ∧
      (∀ i ≤ k-1,
        |partialU m.domain ((partialV m.domain)^[i] m.radius) (u,V)-
          partialU B ((partialV B)^[i] r) (u,0)| ≤ C_PA*V*|u|^(((i:ℝ)+1)*w))) →
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      exteriorEnergyV m.domain (Ren227.renormalizedScalarField k B φ m.scalar)
        (-ε) i (u,V) ≤ C₄*V^2*|u|^(2*((i:ℝ)+1)*w)) →
    ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |partialU m.domain ((partialV m.domain)^[i] m.scalar) (u,V)-
        partialU B ((partialV B)^[i] φ) (u,0)| ≤ C*V*|u|^(((i:ℝ)+1)*w-1) := by
  let w := Elem.b0c n^2+1
  let R := max 1 (C_H+C_PA)
  have hR : 1 ≤ R := le_max_left _ _
  have hPR : C_PA ≤ R := by dsimp [R]; linarith [le_max_right 1 (C_H+C_PA)]
  obtain ⟨L,hL,hlog⟩ := radius_log_coefficients_of_bounds k R hR
  obtain ⟨Clow,hClow,hlow⟩ := mainPropositionAuxiliaryExteriorRegion_pointwiseDvPhiLow n k C_H C₄ hCH hC₄
  let P := (k+2)*C_H+C₄+Clow+1
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hw : 0 ≤ w := by dsimp [w]; positivity
  by_cases hk : 2 ≤ k
  · obtain ⟨C,hC,hbound⟩ := scalar_mixed_increments_of_coefficients k w L P C_H hk hw hL.le hP hCH
    refine ⟨C,hC,?_⟩
    intro Λ uIn ε T S Ω2 r φ y hε hεin huIn hT hT1 hS
    dsimp only
    intro hs h3 h4 h9 hy hy0 hy1 m hfull h2 h4r hA4
    let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
    let D := Icc uIn (-ε) ×ˢ Icc 0 T
    have hab : uIn < -ε := by linarith
    have hD : m.domain = D := subset_antisymm m.sub hfull
    have hsa : IsDoubleNullSolution k Λ D m.lapse m.radius m.scalar := by rw [← hD]; exact m.solution
    have hLow := hlow Λ uIn ε T S Ω2 r φ y hε hεin huIn hT hT1 hS hs h3 hy hy0 hy1 m hfull hA4
    have htrace := Bt233.development_traces hs hS hy0 m
    have hr0 : ∀ u ∈ Icc uIn (-ε), 0 < r (u,0) := by
      intro u hu
      rw [← (htrace.1 u hu).1]
      exact m.positive (u,0) (m.contains (Or.inr ⟨hu,rfl⟩)) (by simp)
    have hren := renormalizedField_of_positiveCone hε hεin hT hS hs hr0 hy hy0 hy1 m
    let c := fun j u => ((partialV B)^[j] φ) (u,0)
    have heq : Ren227.renormalizedScalarField k B φ m.scalar =
        fun p => m.scalar p-Ren227.taylorVPart k c 0 p := by
      funext p
      rw [Ren227.taylorVPart_eq]
      rfl
    have hDI : m.domain ⊆ Icc uIn (-ε) ×ˢ (univ : Set ℝ) :=
      fun p hp => ⟨(m.sub hp).1,mem_univ _⟩
    have hjets : ∀ u ∈ Icc uIn (-ε), ∀ j ≤ k,
        ((partialV m.domain)^[j] m.scalar) (u,0) = ((partialV B)^[j] φ) (u,0) := by
      intro u hu j hj
      have hz := (hren.2.2 u hu).2 j hj
      rw [heq,Ren227.iterate_partialV_sub_taylor hDI m.solution.2.1
        m.solution.2.2.2.2.1 c hren.1 hj (show (u,0) ∈ m.domain from m.contains (Or.inr ⟨hu,rfl⟩))] at hz
      dsimp only at hz
      rw [Ren227.taylorVPart_zero k c hj u] at hz
      exact sub_eq_zero.mp hz
    have hmix := Pa236.p52gPa_bottom_mixedJets (k := k-1) hab hs.2.1 m.solution.2.1
      (fun u hu => show (u,0) ∈ B from ⟨hu,by constructor <;> linarith⟩)
      (fun u hu => show (u,0) ∈ m.domain from m.contains (Or.inr ⟨hu,rfl⟩))
      (hs.2.2.2.2.1.of_le (by exact_mod_cast (show k-1+1 ≤ k by omega)))
      (m.solution.2.2.2.2.1.of_le (by exact_mod_cast (show k-1+1 ≤ k by omega)))
      (fun u hu j hj => hjets u hu j (by omega))
    have hflux : ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        (∫ t in 0..V, (((partialV m.domain)^[i+1]
          (fun p => m.scalar p-Ren227.taylorVPart k c 0 p)) (u,t))^2) ≤
            C₄*V^2*|u|^(2*((i:ℝ)+1)*w) := by
      intro u hu V hV i hi
      rw [← heq]
      exact (outgoing_flux_le_energyV m.domain _ hu.2 hV.1 i).trans (hA4 u hu V hV i hi)
    have hPure := scalar_pure_integral_of_taylor_flux c hT1 hw hCH hC₄ m.solution.2.1 hDI hfull
      m.solution.2.2.2.2.1 hren.1 h3 hflux
    rw [hD] at h2 h4r hLow hmix hPure
    have hx (u : ℝ) (hu : u ∈ Icc uIn (-ε)) : 0 < |u| ∧ |u| ≤ 1 := by
      have hu0 : u < 0 := by linarith [hu.2]
      have huIn0 : uIn < 0 := by linarith
      refine ⟨abs_pos.mpr hu0.ne,?_⟩
      rw [abs_of_neg hu0,abs_of_neg huIn0] at *
      linarith [hu.1]
    have hrange : ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
        |u|/4 ≤ m.radius (u,V) ∧ m.radius (u,V) ≤ |u| :=
      fun u hu V hV => ⟨(h2 u hu V hV).1,(h2 u hu V hV).2.1⟩
    have hnorm : ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV D)^[j] m.radius) (u,V)| ≤ R*|u|^((j:ℝ)*w+1) := by
      intro u hu V hV j hj hjk
      have hj' : j-1+1 = j := by omega
      have hjc : ((j-1:ℕ):ℝ)+1 = (j:ℝ) := by exact_mod_cast hj'
      have hh := ((h2 u hu V hV).2.2 (j-1) (by omega)).1
      rw [hj',hjc] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right hPR (by positivity))
    have hradmix : ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ j ≤ k-1,
        |partialU D ((partialV D)^[j] m.radius) (u,V)| ≤ R*|u|^((j:ℝ)*w) := by
      intro u hu V hV j hj
      have hp : |u|^(((j:ℝ)+1)*w) ≤ |u|^((j:ℝ)*w) :=
        Real.rpow_le_rpow_of_exponent_ge (hx u hu).1 (hx u hu).2 (by nlinarith)
      have hi : C_PA*V*|u|^(((j:ℝ)+1)*w) ≤ C_PA*|u|^((j:ℝ)*w) := by
        calc
          _ ≤ C_PA*1*|u|^((j:ℝ)*w) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hV.2.trans hT1) hPA) hp (by positivity) (by positivity)
          _ = _ := by ring
      have hh := abs_add_le
        (partialU D ((partialV D)^[j] m.radius) (u,V)-partialU B ((partialV B)^[j] r) (u,0))
        (partialU B ((partialV B)^[j] r) (u,0))
      rw [sub_add_cancel] at hh
      apply (hh.trans (add_le_add (((h4r u hu V hV).2 j hj).trans hi) (h9 u hu j hj))).trans
      have hHR : C_PA+C_H ≤ R := by dsimp [R]; linarith [le_max_right 1 (C_H+C_PA)]
      nlinarith [mul_le_mul_of_nonneg_right hHR (Real.rpow_nonneg (abs_nonneg u) ((j:ℝ)*w))]
    have hlogs := hlog uIn (-ε) T w m.radius hab (neg_neg_of_pos hε) hT hsa.2.2.2.1 hrange hnorm hradmix
    have hres := hbound uIn (-ε) T Λ m.lapse m.radius m.scalar hab (neg_neg_of_pos hε) huIn hT hT1 hsa
      (fun p hp => (div_pos (hx p.1 hp.1).1 (by norm_num)).trans_le (hrange p.1 hp.1 p.2 hp.2).1)
      (fun u hu V hV => ⟨(hlogs u hu V hV).2,(hlogs u hu V hV).1⟩)
      (by
        intro u hu V hV j hj hjk
        have hh := ExtOwnerB.scalar_weight (hx u hu).1 (hx u hu).2
          ⟨hV.1,hV.2.trans hT1⟩ hw hClow.le (h3 u hu j hj (by omega)) (hLow u hu V hV j hjk)
        have hCP : C_H+Clow ≤ P := by dsimp [P]; nlinarith
        exact hh.trans (mul_le_mul_of_nonneg_right hCP (by positivity)))
      (by
        intro u hu V hV j hj hjk
        have hh := hPure u hu (hx u hu).1 (hx u hu).2 V hV j hj hjk
        have hCP : (k+1)*C_H+C₄+1 ≤ P := by dsimp [P]; nlinarith
        exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCP hV.1) (by positivity)))
      (by
        intro u hu
        have hh := hmix u hu 0 (by omega)
        simp only [Function.iterate_zero_apply] at hh
        rw [hh]
        simpa only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_sub] using h4 u hu 0 (by omega))
    intro u hu V hV i hi
    rw [hD,← hmix u hu i hi]
    exact hres u hu V hV i hi
  · refine ⟨1,by norm_num,?_⟩
    intro Λ uIn ε T S Ω2 r φ y hε hεin huIn hT hT1 hS
    dsimp only
    intro hs
    exact (hk hs.1).elim

end CriticalCollapse.ExtOwnerA
