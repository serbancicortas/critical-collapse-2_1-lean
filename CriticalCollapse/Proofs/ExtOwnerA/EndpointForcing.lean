module

public import CriticalCollapse.Proofs.ExtOwnerA.EndpointLogSolutions
public import CriticalCollapse.Proofs.ExtOwnerA.EndpointForcingSolutions
public import CriticalCollapse.Proofs.ExtOwnerA.RadiusEndpoint

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set P5a288

/-- Graph node P:main-proposition-auxiliary-exterior-region#bootstrap-closure
(source L2126): the endpoint delta=w forcing bound follows from A1w and
PA, including all finite Taylor residual terms. Coefficients precede both
original bootstrap deltas, epsilon and every development/rectangle. -/
theorem auxiliary_endpoint_forcing (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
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
      |Cm232.renormalizedForcing {s | (s,V) ∈ m.domain} m.domain m.radius ψ i (u,V)| ≤
        C*V*|u|^(((i:ℝ)+2)*w-1) := by
  obtain ⟨A,Ua,hA,hUa,hUa1,hpa⟩ := Pa236.p52gPa n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨M,Um,hM,hUm,_hUm1,hendpoint⟩ := p5impA1_endpoint n k hn hk Λ κ C_H hΛ hκ hCH
  let R := C_H+A+M+1
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hAR : A ≤ R := by dsimp [R]; linarith
  have hHR : C_H ≤ R := by dsimp [R]; linarith
  have hAHR : A+C_H ≤ R := by dsimp [R]; linarith
  have hMR : M ≤ R := by dsimp [R]; linarith
  obtain ⟨L,hL,hlr⟩ := radius_log_solutions_with_coefficient k R hR
  let C₀ := max C_H L+1
  have hC₀ : 1 ≤ C₀ := by dsimp [C₀]; linarith [le_max_left C_H L]
  have hHC₀ : C_H ≤ C₀ := by dsimp [C₀]; linarith [le_max_left C_H L]
  have hLC₀ : L ≤ C₀ := by dsimp [C₀]; linarith [le_max_right C_H L]
  obtain ⟨K,hK,hforcing⟩ := forcing_solutions_at_endpoint k hk C₀ hC₀
  refine ⟨K,min Ua Um,hK,lt_min hUa hUm,(min_le_left _ _).trans hUa1,?_⟩
  intro uIn ε T S hε hεin huIn hT hT1 hS b y hy hy0 hy1 m δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht
  dsimp only
  intro hrect hboot
  let Ω2 := b.lapse
  let r := b.radius
  let φ := b.scalar
  let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
  let w := Elem.b0c n^2+1
  have hs := b.solution
  have h8 := fun u hu j (hj : j ≤ k) => b.radiusJets u hu j (by omega)
  have h9 := fun u hu j (hj : j ≤ k) => b.radiusMixedJets u hu j (by omega)
  have huA := huIn.trans (min_le_left Ua Um)
  have huM := huIn.trans (min_le_right Ua Um)
  have hδPA : 2-Elem.b0alpha n ≤ δ₁ :=
    (Elem.b0Par_two_sub_alpha n hn).2.2.le.trans hδ₁.le
  have hp := hpa uIn ε hε hεin huA T S hT hT1 hS Ω2 r φ hs
    b.radiusValue b.radiusU b.radiusV h8
    (by simpa only [add_sub_cancel_right] using b.lapseValue)
    (fun u hu j hj hjk => b.logLapseJets u hu j hj (by omega))
    y hy hy0 hy1 m δ₁ δ₂ hδPA hδ₁₂ hδ₂ a ha t ht
    (fun u hu V hV => hrect ⟨hu,hV⟩)
    (fun u hu V hV i hi => (hboot u hu V hV i hi).1)
    (fun u hu V hV i hi => (hboot u hu V hV i hi).2.1)
  have hEnd := hendpoint uIn ε T S hε hεin huM hT hT1 hS b y hy hy0 hy1 m
    δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht hrect hboot
  have hab : uIn < -ε := by linarith
  have htrace := (Bt233.development_traces hs hS hy0 m).1
  have hr0 : ∀ u ∈ Icc uIn (-ε), 0 < r (u,0) := by
    intro u hu
    change 0 < b.radius (u,0)
    rw [← (htrace u hu).1]
    exact m.positive (u,0) (m.contains (Or.inr ⟨hu,rfl⟩)) (by simp)
  have hLR (u : ℝ) (hu : u ∈ Icc a (-ε)) (V : ℝ) (hV : V ∈ Icc 0 t) :
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV m.domain)^[j] (fun p => Real.log (m.radius p))) (u,V)| ≤
          L*|u|^((j:ℝ)*(Elem.b0c n^2+1)) ∧
        |((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j] (fun p => Real.log (r p))) (u,0)| ≤
          L*|u|^((j:ℝ)*(Elem.b0c n^2+1)) ∧
        |((partialV m.domain)^[j] (fun p => Real.log (m.radius p))) (u,V)-
          ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j] (fun p => Real.log (r p))) (u,0)| ≤
          L*V*|u|^((j:ℝ)*(Elem.b0c n^2+1)+w)) ∧
      (∀ j ≤ k-1,
        |partialU m.domain ((partialV m.domain)^[j] (fun p => Real.log (m.radius p))) (u,V)| ≤
          L*|u|^((j:ℝ)*(Elem.b0c n^2+1)-1) ∧
        |partialU (Icc uIn (-ε) ×ˢ Icc (-S) 0)
          ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j] (fun p => Real.log (r p))) (u,0)| ≤
          L*|u|^((j:ℝ)*(Elem.b0c n^2+1)-1) ∧
        |partialU m.domain ((partialV m.domain)^[j] (fun p => Real.log (m.radius p))) (u,V)-
          partialU (Icc uIn (-ε) ×ˢ Icc (-S) 0)
            ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j] (fun p => Real.log (r p))) (u,0)| ≤
          L*V*|u|^((j:ℝ)*(Elem.b0c n^2+1)-1+w)) := by
    let w := Elem.b0c n^2+1
    let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
    have hw : 0 < w := by dsimp [w]; positivity
    have huB : u ∈ Icc uIn (-ε) := ⟨ha.1.trans hu.1,hu.2⟩
    have hu0 : u < 0 := by linarith [hu.2]
    have huIn0 : uIn < 0 := by linarith
    have hx : 0 < |u| := abs_pos.mpr hu0.ne
    have hx1 : |u| ≤ 1 := by
      have hi := huA.trans hUa1
      rw [abs_of_neg huIn0] at hi
      rw [abs_of_neg hu0]
      linarith [huB.1]
    have hV0 : 0 ≤ V := hV.1
    have hV1 : V ≤ 1 := hV.2.trans (ht.2.trans hT1)
    have hzero : (0:ℝ) ∈ Icc 0 t := ⟨le_rfl,ht.1⟩
    obtain ⟨_hp1,_hp1b,hrlo,hrhi,hjets,_hlapse,_hlog,_hdu,hmix⟩ := hp u hu V hV
    obtain ⟨_hp01,_hp01b,hrblo,hrbhi,_hj0,_hl0,_hlog0,_hdu0,_hm0⟩ := hp u hu 0 hzero
    rw [(htrace u huB).1] at hrblo hrbhi
    have hpoint := hlr hab hT hS hs hr0 m.relativeOpen m.solution
      (fun p hp => m.positive p hp (by simp)) (hrect ⟨hu,hV⟩)
      w w hw le_rfl hx hx1 hrlo hrhi hrblo hrbhi
    apply hpoint
    · intro j hj hjk
      have hj1 : j-1+1 = j := by omega
      have hcast : ((j-1:ℕ):ℝ)+1 = (j:ℝ) := by exact_mod_cast hj1
      have hh := (hjets (j-1) (by omega)).1
      rw [hj1,hcast] at hh
      exact hh.trans (by gcongr)
    · intro j _hj hjk
      exact (h8 u huB j hjk).trans (by gcongr)
    · have hh := (hjets 0 (by omega)).2
      simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_add,one_mul] at hh
      exact hh.trans (by gcongr)
    · intro j hj hjk
      have hj1 : j-1+1 = j := by omega
      have hcast : ((j-1:ℕ):ℝ)+1 = (j:ℝ) := by exact_mod_cast hj1
      have hh := hEnd u hu V hV (j-1) (by omega)
      change |((partialV m.domain)^[j-1+1] m.radius) (u,V)-
        ((partialV B)^[j-1+1] r) (u,0)| ≤ M*V*|u|^((((j-1:ℕ):ℝ)+2)*w+1) at hh
      rw [hj1] at hh
      have hcast2 : ((j-1:ℕ):ℝ)+2 = (j:ℝ)+1 := by rw [← hcast]; ring
      rw [hcast2] at hh
      rw [show ((j:ℝ)+1)*w+1 = (j:ℝ)*w+1+w by ring] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hMR hV0) (by positivity))
    · intro j hj
      have hb := h9 u huB j (hj.trans (Nat.sub_le _ _))
      have hd := hmix j hj
      have hwgt := Pa236.p52gPa_weight_absorption hx hx1 hV0 hV1 hw.le (A := (j:ℝ)*w)
      have hinc : A*V*|u|^(((j:ℝ)+1)*w) ≤ A*|u|^((j:ℝ)*w) := by
        rw [show ((j:ℝ)+1)*w = (j:ℝ)*w+w by ring]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hwgt hA.le
      calc
        _ ≤ |partialU m.domain ((partialV m.domain)^[j] m.radius) (u,V)-
              partialU B ((partialV B)^[j] r) (u,0)|+
            |partialU B ((partialV B)^[j] r) (u,0)| := by
          have he : partialU m.domain ((partialV m.domain)^[j] m.radius) (u,V) =
              (partialU m.domain ((partialV m.domain)^[j] m.radius) (u,V)-
                partialU B ((partialV B)^[j] r) (u,0))+
                partialU B ((partialV B)^[j] r) (u,0) := by ring
          conv_lhs => rw [he]
          exact abs_add_le _ _
        _ ≤ A*|u|^((j:ℝ)*w)+C_H*|u|^((j:ℝ)*w) := add_le_add (hd.trans hinc) hb
        _ ≤ R*|u|^((j:ℝ)*w) := by nlinarith [Real.rpow_nonneg (abs_nonneg u) ((j:ℝ)*w)]
    · intro j hj
      exact (h9 u huB j (hj.trans (Nat.sub_le _ _))).trans (by gcongr)
    · intro j hj
      exact (hmix j hj).trans (by gcongr)
  intro u hu V hV i hi
  have huB : u ∈ Icc uIn (-ε) := ⟨ha.1.trans hu.1,hu.2⟩
  have hu0 : u < 0 := by linarith [hu.2]
  have hui0 : uIn < 0 := by linarith
  have hx : 0 < |u| := abs_pos.mpr hu0.ne
  have hx1 : |u| ≤ 1 := by
    have hh := huA.trans hUa1
    rw [abs_of_neg hu0,abs_of_neg hui0] at *
    linarith [huB.1]
  have hh := hforcing hab hT hS hs hr0 m.relativeOpen m.solution
    (fun p hp => m.positive p hp (by simp)) (by omega : i+1 ≤ k) (hrect ⟨hu,hV⟩)
    w w (by dsimp [w]; positivity) le_rfl hx hx1 (hV.2.trans (ht.2.trans hT1))
    (fun j hj hjk => (b.scalarJets u huB j hj hjk).trans (by gcongr))
    (fun j hj => (b.scalarMixedJets u huB j hj).trans (by gcongr))
    (fun j hj => ((hLR u hu V hV).2 j hj).2.1.trans (by gcongr))
    (fun j hj hjk => ((hLR u hu V hV).1 j hj hjk).2.1.trans (by gcongr))
    (fun j hj => ((hLR u hu V hV).2 j hj).1.trans (by gcongr))
    (fun j hj hjk => ((hLR u hu V hV).1 j hj hjk).1.trans (by gcongr))
    (fun j hj hjk => by rw [abs_sub_comm]; exact ((hLR u hu V hV).1 j hj hjk).2.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hLC₀ hV.1) (by positivity)))
    (fun j hj => by rw [abs_sub_comm]; exact ((hLR u hu V hV).2 j hj).2.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hLC₀ hV.1) (by positivity)))
  change _ ≤ K*V*|u|^(((i:ℝ)+1)*w+w-1) at hh
  rw [show ((i:ℝ)+1)*w+w-1 = ((i:ℝ)+2)*w-1 by ring] at hh
  exact hh

end CriticalCollapse.ExtOwnerA
