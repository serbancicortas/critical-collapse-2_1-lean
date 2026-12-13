module

public import CriticalCollapse.Proofs.ExtOwnerA.ImproveLapse
public import CriticalCollapse.Proofs.ExtOwnerA.LowRectangle
public import CriticalCollapse.Proofs.ExtOwnerA.RadiusIncrement
public import CriticalCollapse.Proofs.ExtOwnerB.Edges

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set P5a288

/-- Graph nodes P5IMP-A1 and P5IMP-W (P51-P52-IMPROVE §§2.5, 3):
the full endpoint radius increment on every source bootstrap rectangle.
PA supplies all lower radius increments; the top one follows by the
complete commuted Ray-v product identity with A2w and scalar low bounds.
Every analytic predecessor is instantiated internally. -/
theorem p5impA1_endpoint (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (Λ κ C_H : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ C U : ℝ, 0 < C ∧ 0 < U ∧ U ≤ 1/2 ∧
    ∀ (uIn ε T S : ℝ), 0 < ε → ε < -uIn → |uIn| ≤ U →
    0 < T → T ≤ 1 → 0 < S →
    ∀ b : ExteriorCharacteristicData n k Λ κ C_H uIn ε S,
    ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) →
    y 0 = b.radius (-ε,0) →
    derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε b.radius 1 →
    ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
    ∀ δ₁ δ₂ : ℝ, 1 < δ₁ → δ₁ < δ₂ → δ₂ < Elem.b0c n^2+1 →
    ∀ a ∈ Icc uIn (-ε), ∀ t ∈ Icc 0 T,
    let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
    let w := Elem.b0c n^2+1
    let ψ := Ren227.renormalizedScalarField k B b.scalar m.scalar
    Icc a (-ε) ×ˢ Icc 0 t ⊆ m.domain →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤
        V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
      |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
        ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) ∧
      exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) ∧
      exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) →
    ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤
        C*V*|u|^(((i:ℝ)+2)*w+1) := by
  obtain ⟨A,U₁,hA,hU₁,hU₁1,hpa⟩ := Pa236.p52gPa n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨L,U₂,hL,hU₂,_hU₂1,hlapse⟩ := p5impA2 n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨P,hP,hscalar⟩ := auxiliary_scalar_low_on_rectangle n k C_H (by linarith)
  let B₀ := A+C_H+L+P+1
  have hB : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hAB : A ≤ B₀ := by dsimp [B₀]; linarith
  have hHB : C_H ≤ B₀ := by dsimp [B₀]; linarith
  have hLB : L ≤ B₀ := by dsimp [B₀]; linarith
  have hPB : P ≤ B₀ := by dsimp [B₀]; linarith
  have hHPB : C_H+P ≤ B₀ := by dsimp [B₀]; linarith
  have hB1 : 1 ≤ B₀ := by dsimp [B₀]; linarith
  obtain ⟨K,hK,htop⟩ := radius_top_increment_of_lower_differences k B₀ hk hB
  let C := max A K
  have hC : 0 < C := hA.trans_le (le_max_left _ _)
  refine ⟨C,min U₁ U₂,hC,lt_min hU₁ hU₂,(min_le_left _ _).trans hU₁1,?_⟩
  intro uIn ε T S hε hεin huIn hT hT1 hS b y hy hy0 hy1 m δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht
  dsimp only
  intro hrect hboot
  let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
  let w := Elem.b0c n^2+1
  have hu₁ := huIn.trans (min_le_left U₁ U₂)
  have hu₂ := huIn.trans (min_le_right U₁ U₂)
  have huIn1 : |uIn| ≤ 1 := (hu₁.trans hU₁1).trans (by norm_num)
  have hab : uIn < -ε := by linarith
  have hδPA : 2-Elem.b0alpha n ≤ δ₁ := (Elem.b0Par_two_sub_alpha n hn).2.2.le.trans hδ₁.le
  have hp := hpa uIn ε hε hεin hu₁ T S hT hT1 hS b.lapse b.radius b.scalar b.solution
    b.radiusValue b.radiusU b.radiusV (fun u hu j hj => b.radiusJets u hu j (by omega))
    (by simpa only [add_sub_cancel_right] using b.lapseValue)
    (fun u hu j hj hjk => b.logLapseJets u hu j hj (by omega))
    y hy hy0 hy1 m δ₁ δ₂ hδPA hδ₁₂ hδ₂ a ha t ht
    (fun u hu V hV => hrect ⟨hu,hV⟩)
    (fun u hu V hV i hi => (hboot u hu V hV i hi).1)
    (fun u hu V hV i hi => (hboot u hu V hV i hi).2.1)
  have hLap := (hlapse uIn ε T S hε hεin hu₂ hT hT1 hS b y hy hy0 hy1 m
    δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht hrect hboot).1
  have htrace := Bt233.development_traces b.solution hS hy0 m
  have hr0 : ∀ u ∈ Icc uIn (-ε), 0 < b.radius (u,0) := by
    intro u hu
    rw [← (htrace.1 u hu).1]
    exact m.positive (u,0) (m.contains (Or.inr ⟨hu,rfl⟩)) (by simp)
  have hbottom := Pa236.p52gPa_development_bottomJets hεin hT hS b.solution hr0 hy hy0 hy1 m
  have husub : Icc a (-ε) ⊆ Icc uIn (-ε) := Icc_subset_Icc ha.1 le_rfl
  by_cases htpos : 0 < t
  · have hLow := hscalar Λ κ uIn ε T S hε hεin huIn1 hT hT1 hS b y hy hy0 hy1 m
      a ha t ht htpos hrect (fun u hu V hV i hi => (hboot u hu V hV i hi).2.2.2)
    intro u hu V hV i hi
    have hu0 : u < 0 := by linarith [hu.2]
    have hx : 0 < |u| := abs_pos.mpr hu0.ne
    have hx1 : |u| ≤ 1 := by
      have huIn0 : uIn < 0 := by linarith
      rw [abs_of_neg hu0,abs_of_neg huIn0] at *
      linarith [(husub hu).1]
    have hzero : (0:ℝ) ∈ Icc 0 t := ⟨le_rfl,htpos.le⟩
    by_cases hitop : i+1 = k
    · have hφbottom (j : ℕ) (hj : j ≤ k-1) :
          ((partialV m.domain)^[j] m.scalar) (u,0) = ((partialV B)^[j] b.scalar) (u,0) := by
        have hh := hLow u hu 0 hzero j hj
        simp only [mul_zero,zero_mul] at hh
        exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
      have hh := htop |u| w t Λ u V m.domain m.lapse m.radius m.scalar hx htpos hV m.solution
        (fun v hv => hrect ⟨hu,hv⟩)
        (by
          intro j hj
          refine ⟨?_,?_,?_⟩
          · by_cases hj0 : j = 0
            · subst j
              simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_add,Real.rpow_one]
              rw [abs_of_pos (m.positive (u,V) (hrect ⟨hu,hV⟩) (by simp))]
              exact (hp u hu V hV).2.2.2.1.trans (by nlinarith)
            · have hj' : j-1+1 = j := by omega
              have hjc : ((j-1:ℕ):ℝ)+1 = (j:ℝ) := by exact_mod_cast hj'
              have hh := ((hp u hu V hV).2.2.2.2.1 (j-1) (by omega)).1
              rw [hj',hjc] at hh
              exact hh.trans (mul_le_mul_of_nonneg_right hAB (by positivity))
          · rw [(hbottom u (husub hu)).1 j (by omega)]
            exact (b.radiusJets u (husub hu) j (by omega)).trans (mul_le_mul_of_nonneg_right hHB (by positivity))
          · rw [(hbottom u (husub hu)).1 j (by omega)]
            exact ((hp u hu V hV).2.2.2.2.1 j hj).2.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hAB hV.1) (by positivity)))
        (by
          intro j hj hjk
          refine ⟨?_,?_,?_⟩
          · exact ((hp u hu V hV).2.2.2.2.2.2.1 j hj hjk).trans (mul_le_mul_of_nonneg_right hAB (by positivity))
          · rw [(hbottom u (husub hu)).2 j (by omega)]
            exact (b.logLapseJets u (husub hu) j hj (by omega)).trans (mul_le_mul_of_nonneg_right hHB (by positivity))
          · rw [(hbottom u (husub hu)).2 j (by omega)]
            exact (hLap u hu V hV j hjk).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hLB hV.1) (by positivity)))
        (by
          intro j hj hjk
          refine ⟨?_,?_,?_⟩
          · have hh := ExtOwnerB.scalar_weight hx hx1 ⟨hV.1,hV.2.trans (ht.2.trans hT1)⟩
              (by dsimp [w]; positivity : 0 ≤ w) hP.le
              (b.scalarJets u (husub hu) j hj (by omega)) (hLow u hu V hV j hjk)
            exact hh.trans (mul_le_mul_of_nonneg_right hHPB (by positivity))
          · rw [hφbottom j hjk]
            exact (b.scalarJets u (husub hu) j hj (by omega)).trans (mul_le_mul_of_nonneg_right hHB (by positivity))
          · rw [hφbottom j hjk]
            exact (hLow u hu V hV j hjk).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hPB hV.1) (by positivity)))
      rw [(hbottom u (husub hu)).1 k (by omega)] at hh
      have hic : (i:ℝ)+1 = (k:ℝ) := by exact_mod_cast hitop
      rw [hitop]
      have he : ((i:ℝ)+2)*w+1 = ((k:ℝ)+1)*w+1 := by rw [show (i:ℝ)+2 = ((i:ℝ)+1)+1 by ring,hic]
      rw [he]
      exact hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right A K) hV.1) (by positivity))
    · have hj : i+1 ≤ k-1 := by omega
      have hh := ((hp u hu V hV).2.2.2.2.1 (i+1) hj).2
      simp only [Nat.cast_add,Nat.cast_one] at hh
      have he : ((i:ℝ)+1+1)*w+1 = ((i:ℝ)+2)*w+1 := by ring
      rw [he] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left A K) hV.1) (by positivity))
  · intro u hu V hV i hi
    have ht0 : t = 0 := by linarith [ht.1]
    have hV0 : V = 0 := by linarith [hV.1,hV.2]
    subst V
    rw [(hbottom u (husub hu)).1 (i+1) (by omega)]
    simp

end CriticalCollapse.ExtOwnerA
