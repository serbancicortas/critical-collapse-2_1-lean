module

public import CriticalCollapse.Proofs.ExtOwnerD.NormalDomain
public import CriticalCollapse.Proofs.P5a288.PositiveCone
public import CriticalCollapse.Proofs.P5a288.Characteristic

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set P5a288

/-- Graph node GT-CONT-N52 ( section 2.10): the four actual
auxiliary quotients are continuous on the full development, with every
prescribed bottom and corner value. The full-domain P52P-N provider is
applied to the actual auxiliary Taylor field. Its outgoing top datum is
zero by the exact characteristic Taylor prescription. -/
theorem gtContN52_auxiliary {n k : ℕ} {Λ κ C_H uIn ε T S δ₁ δ₂ : ℝ}
    (hε : 0 < ε) (hεin : ε < -uIn) (hT : 0 < T) (hS : 0 < S)
    (b : ExteriorCharacteristicData n k Λ κ C_H uIn ε S)
    {y : ℝ → ℝ} (hy : ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T))
    (hy0 : y 0 = b.radius (-ε,0))
    (hy1 : derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε b.radius 1)
    (m : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y) :
    let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
    let w := Elem.b0c n^2+1
    let ψ := Ren227.renormalizedScalarField k B b.scalar m.scalar
    ∀ i ≤ k-1,
      (ContinuousOn (exteriorQ1 B m.domain b.radius m.radius w δ₁ i) m.domain ∧
      ContinuousOn (exteriorQ2 B m.domain b.lapse m.lapse w δ₂ i) m.domain ∧
      ContinuousOn (exteriorQ3 m.domain ψ (-ε) w i) m.domain ∧
      ContinuousOn (exteriorQ4 m.domain ψ (-ε) w i) m.domain) ∧
      (∀ u ∈ Icc uIn (-ε),
        exteriorQ1 B m.domain b.radius m.radius w δ₁ i (u,0) =
          |((partialV B)^[i+2] b.radius) (u,0)|/|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
        exteriorQ2 B m.domain b.lapse m.lapse w δ₂ i (u,0) =
          |((partialV B)^[i+1] (fun p => Real.log (b.lapse p))) (u,0)|/|u|^((i:ℝ)*w+δ₂) ∧
        exteriorQ3 m.domain ψ (-ε) w i (u,0) = 0 ∧
        exteriorQ4 m.domain ψ (-ε) w i (u,0) = 0) ∧
      (exteriorQ1 B m.domain b.radius m.radius w δ₁ i (-ε,0) =
          |((partialV B)^[i+2] b.radius) (-ε,0)|/ε^(((i:ℝ)+1)*w+1+δ₁) ∧
        exteriorQ2 B m.domain b.lapse m.lapse w δ₂ i (-ε,0) =
          |((partialV B)^[i+1] (fun p => Real.log (b.lapse p))) (-ε,0)|/ε^((i:ℝ)*w+δ₂) ∧
        exteriorQ3 m.domain ψ (-ε) w i (-ε,0) = 0 ∧
        exteriorQ4 m.domain ψ (-ε) w i (-ε,0) = 0) := by
  let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
  let I := Icc uIn (-ε)
  let c := fun j u => ((partialV B)^[j] b.scalar) (u,0)
  let d := fun j u => ((partialV m.domain)^[j] m.scalar) (u,0)
  let ψ := Ren227.renormalizedScalarField k B b.scalar m.scalar
  let ψD := fun p => m.scalar p-Ren227.taylorVPart k d 0 p
  have hab : uIn < -ε := by linarith
  have htrace := Bt233.development_traces b.solution hS hy0 m
  have hr0 : ∀ u ∈ I, 0 < b.radius (u,0) := by
    intro u hu
    rw [← (htrace.1 u hu).1]
    exact m.positive (u,0) (m.contains (Or.inr ⟨hu,rfl⟩)) (by simp)
  have hren := renormalizedField_of_positiveCone hε hεin hT hS b.solution hr0 hy hy0 hy1 m
  have hDI : m.domain ⊆ I ×ˢ (univ : Set ℝ) := fun p hp => ⟨(m.sub hp).1,mem_univ _⟩
  have heq : ψ = fun p => m.scalar p-Ren227.taylorVPart k c 0 p := by
    funext p
    rw [Ren227.taylorVPart_eq]
    rfl
  have hjets : ∀ u ∈ I, ∀ j ≤ k, d j u = c j u := by
    intro u hu j hj
    have hz := (hren.2.2 u hu).2 j hj
    rw [show Ren227.renormalizedScalarField k B b.scalar m.scalar = ψ from rfl,
      heq,Ren227.iterate_partialV_sub_taylor hDI m.solution.2.1 m.solution.2.2.2.2.1 c hren.1 hj
      (show (u,0) ∈ m.domain from m.contains (Or.inr ⟨hu,rfl⟩))] at hz
    dsimp only at hz
    rw [Ren227.taylorVPart_zero k c hj u] at hz
    exact sub_eq_zero.mp hz
  have hd : ∀ j ≤ k, DifferentiableOn ℝ (d j) I := by
    intro j hj
    exact (hren.1 j hj).congr (fun u hu => hjets u hu j hj)
  have hψ : EqOn ψD ψ m.domain := by
    intro p hp
    rw [heq]
    dsimp only [ψD]
    congr 1
    unfold Ren227.taylorVPart
    apply Finset.sum_congr rfl
    intro j hj
    rw [hjets p.1 (m.sub hp).1 j (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj)]
  have htop : ∀ V ∈ Icc 0 T, ((partialV m.domain)^[k] ψD) (-ε,V) = 0 := by
    intro V hV
    rw [Ren227.iterate_partialV_sub_taylor hDI m.solution.2.1 m.solution.2.2.2.2.1 d hd le_rfl
      (show (-ε,V) ∈ m.domain from m.contains (Or.inl ⟨rfl,hV⟩))]
    dsimp only
    rw [Bt233.iterate_partialV_trace (uniqueDiffOn_Icc hT) m.solution.2.1
      (fun v hv => m.contains (Or.inl ⟨rfl,hv⟩)) k m.solution.2.2.2.2.1 V hV,
      iteratedDerivWithin_congr (fun v hv => (htrace.2 v hv).1) hV,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT)
        ((Ode.contDiff_taylorPoly k (Data223.backgroundJet S ε b.scalar)).of_le (by simp)).contDiffAt hV,
      Ren227.taylorVPart_eq]
    have hpoly : Ode.taylorPoly k (fun j => d j (-ε)) =
        Ode.taylorPoly k (Data223.backgroundJet S ε b.scalar) := by
      funext v
      unfold Ode.taylorPoly
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only
      rw [hjets (-ε) ⟨hab.le,le_rfl⟩ j (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj)]
      rw [Data223.backgroundJet_eq_partialV hab hS b.solution.2.1 b.solution.2.2.2.2.1
        (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj)]
    rw [hpoly,sub_self]
  have hN := (ExtOwnerD.p52pN (β := Elem.b0c n^2+1) (δ₁ := δ₁) (δ₂ := δ₂)
    (C_L := 0) hab (by linarith) hT le_rfl m.relativeOpen m.past m.contains m.solution
    (fun p hp => m.positive p hp (by simp))
    (by intro V hV; rw [htop V hV]; simp)).1
  have hRJ := Pa236.p52gPa_development_bottomJets hεin hT hS b.solution hr0 hy hy0 hy1 m
  have hnormal (j : ℕ) : EqOn ((partialV m.domain)^[j] ψD) ((partialV m.domain)^[j] ψ) m.domain :=
    Calc.iterate_partialV_congr j hψ
  have hmixed (j : ℕ) : EqOn (partialU m.domain ((partialV m.domain)^[j] ψD))
      (partialU m.domain ((partialV m.domain)^[j] ψ)) m.domain :=
    fun p hp => Calc.partialU_congr (hnormal j) hp
  have hpast {p : ℝ × ℝ} (hp : p ∈ m.domain) {u v : ℝ}
      (hu : u ∈ Icc p.1 (-ε)) (hv : v ∈ Icc 0 p.2) : (u,v) ∈ m.domain :=
    m.past.2 p hp (u,v) ⟨⟨(m.sub hp).1.1.trans hu.1,hu.2⟩,
      hv.1,hv.2.trans (m.sub hp).2.2⟩ ⟨hu.1,hv.2⟩
  have hflux (i : ℕ) : EqOn (exteriorFluxU m.domain ψD (-ε) i)
      (exteriorFluxU m.domain ψ (-ε) i) m.domain := by
    intro p hp
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (m.sub hp).1.2] at hu
    dsimp only [exteriorFluxU]
    rw [hmixed i (hpast hp hu ⟨(m.sub hp).2.1,le_rfl⟩)]
  have henergy (i : ℕ) : EqOn (exteriorEnergyV m.domain ψD (-ε) i)
      (exteriorEnergyV m.domain ψ (-ε) i) m.domain := by
    intro p hp
    apply congrArg₂ (fun x y : ℝ => x+y)
    · apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le (m.sub hp).2.1] at hv
      dsimp only
      rw [hnormal (i+1) (hpast hp ⟨le_rfl,(m.sub hp).1.2⟩ hv)]
    · apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (m.sub hp).1.2] at hu
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le (m.sub hp).2.1] at hv
      dsimp only
      rw [hnormal (i+1) (hpast hp hu hv)]
  dsimp only
  intro i hi
  have hik : i+1 ≤ k := by have := m.solution.1; omega
  have hcont := hN i hi
  refine ⟨⟨hcont.1.congr ?_,hcont.2.1.congr ?_,hcont.2.2.1.congr ?_,hcont.2.2.2.congr ?_⟩,?_,?_⟩
  · intro p hp
    unfold exteriorQ1
    split_ifs
    · rw [(hRJ p.1 (m.sub hp).1).1 (i+2) (by omega)]
    · rw [(hRJ p.1 (m.sub hp).1).1 (i+1) (by omega)]
  · intro p hp
    unfold exteriorQ2
    split_ifs
    · rw [(hRJ p.1 (m.sub hp).1).2 (i+1) hik]
    · rw [(hRJ p.1 (m.sub hp).1).2 i (by omega)]
  · intro p hp
    unfold exteriorQ3
    split_ifs
    · rfl
    · rw [hflux i hp]
  · intro p hp
    unfold exteriorQ4
    split_ifs
    · rfl
    · rw [henergy i hp]
  · intro u hu
    simp only [exteriorQ1,exteriorQ2,exteriorQ3,exteriorQ4,ite_true, and_self]
  · simp only [exteriorQ1,exteriorQ2,exteriorQ3,exteriorQ4,ite_true,abs_neg,abs_of_pos hε, and_self]

end CriticalCollapse.ExtOwnerA
