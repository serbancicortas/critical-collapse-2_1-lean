module

public import CriticalCollapse.Proofs.ExtOwnerD.TopActual
public import CriticalCollapse.Proofs.MiscBGA.QuotientQ12
public import CriticalCollapse.Proofs.MiscBGA.QuotientQ3

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set MeasureTheory

/-- Graph node P52P-N, compact
characteristic-rectangle form: every normalized quotient Q1–Q4 has a joint
continuous extension, with the source boundary values, and the top scalar
remainder is O(V) uniformly on the rectangle. Only L1 at j=k is used
from the outgoing data. F1/F2 and the actual top residual are proved
internally. All weights and both terms of the Q4 energy are retained. -/
theorem p52pN_on_rectangle {k : ℕ} {Λ a b T β δ₁ δ₂ C_L : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hab : a < b) (hb : b < 0) (hT : 0 < T) (hCL : 0 ≤ C_L)
    (hs : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ω2 r φ)
    (hrpos : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < r p)
    (hL1 : ∀ V ∈ Icc 0 T,
      |scalarRemainderJet k (Icc a b ×ˢ Icc 0 T) φ k (b,V)| ≤ C_L*V*|b|^(((k:ℝ)+1)*β)) :
    let D := Icc a b ×ˢ Icc 0 T
    let jet := fun f j => ((partialV D)^[j] f)
    let ψ := scalarRemainderJet k D φ
    let mψ := mixedScalarRemainderJet k (Icc a b) D φ
    (∃ C : ℝ, 0 < C ∧ ∀ p ∈ D, |ψ k p| ≤ C*p.2) ∧
    ∀ i : ℕ, i ≤ k-1 → ∃ Q1 Q2 Q3 Q4 : ℝ × ℝ → ℝ,
      Continuous Q1 ∧ Continuous Q2 ∧ Continuous Q3 ∧ Continuous Q4 ∧
      (∀ p ∈ D, 0 < p.2 →
        Q1 p=|jet r (i+1) p-jet r (i+1) (p.1,0)|/(p.2*|p.1|^(((i:ℝ)+1)*β+1+δ₁)) ∧
        Q2 p=|jet (fun q => Real.log (Ω2 q)) i p-jet (fun q => Real.log (Ω2 q)) i (p.1,0)|/
          (p.2*|p.1|^((i:ℝ)*β+δ₂)) ∧
        Q3 p=(∫ s in p.1..b, |s| *(mψ i (s,p.2))^2)/(p.2^2*|p.1|^(2*((i:ℝ)+1)*β)) ∧
        Q4 p=((∫ t in (0:ℝ)..p.2, (ψ (i+1) (p.1,t))^2)+
          (∫ s in p.1..b, ∫ t in (0:ℝ)..p.2, |s|⁻¹*(ψ (i+1) (s,t))^2))/
          (p.2^2*|p.1|^(2*((i:ℝ)+1)*β))) ∧
      (∀ u ∈ Icc a b,
        Q1 (u,0)=|jet r (i+2) (u,0)|/|u|^(((i:ℝ)+1)*β+1+δ₁) ∧
        Q2 (u,0)=|jet (fun q => Real.log (Ω2 q)) (i+1) (u,0)|/|u|^((i:ℝ)*β+δ₂) ∧
        Q3 (u,0)=0 ∧ Q4 (u,0)=0) := by
  let I := Icc a b
  let J := Icc 0 T
  let D := I ×ˢ J
  let jet := fun f j => ((partialV D)^[j] f)
  let ψ := scalarRemainderJet k D φ
  let mψ := mixedScalarRemainderJet k I D φ
  have hIn : I.Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
  have hJn : J.Nontrivial := ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  have h0 : (0:ℝ) ∈ J := ⟨le_rfl,hT.le⟩
  have hweight (e : ℝ) : ContinuousOn (fun u => |u|^e) I :=
    continuousOn_id.abs.rpow_const (fun u hu => Or.inl (abs_pos.mpr (hu.2.trans_lt hb).ne).ne')
  have hweightp (e : ℝ) : ∀ u ∈ I, 0 < |u|^e :=
    fun u hu => Real.rpow_pos_of_pos (abs_pos.mpr (hu.2.trans_lt hb).ne) _
  have htop := p52pN_top hab hb hT hCL
    (hweight (2*(k:ℝ)*β)) (hweightp (2*(k:ℝ)*β)) hs hrpos hL1
  change (∃ C : ℝ, 0 < C ∧ ∀ p ∈ D, |ψ k p| ≤ C*p.2) ∧ _
  refine ⟨htop.1,?_⟩
  intro i hi
  have hik : i+1 ≤ k := by have := hs.1; omega
  have hri : ContDiffOn ℝ 1 (jet r (i+1)) D :=
    Calc.contDiffOn_iterate_partialV hs.2.1 (i+1) 1 (hs.2.2.2.1.of_le (by norm_cast; omega))
  have hω : ContDiffOn ℝ k (fun p => Real.log (Ω2 p)) D :=
    hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hωi : ContDiffOn ℝ 1 (jet (fun p => Real.log (Ω2 p)) i) D :=
    Calc.contDiffOn_iterate_partialV hs.2.1 i 1 (hω.of_le (by norm_cast; omega))
  have hNr0 := normalC1_of_contDiffOn hs.2.1 hri
  have hNω0 := normalC1_of_contDiffOn hs.2.1 hωi
  have hNr : NormalC1 I J (fun p => jet r (i+1) p-jet r (i+1) (p.1,0)) (jet r (i+2)) := by
    apply (hNr0.sub (normalC1_bottom h0 hNr0.1)).congr (fun p hp => rfl)
    intro p hp
    simp only [sub_zero,jet,show i+2=i+1+1 by omega,Function.iterate_succ_apply']
    rfl
  have hNω : NormalC1 I J
      (fun p => jet (fun q => Real.log (Ω2 q)) i p-jet (fun q => Real.log (Ω2 q)) i (p.1,0))
      (jet (fun q => Real.log (Ω2 q)) (i+1)) := by
    apply (hNω0.sub (normalC1_bottom h0 hNω0.1)).congr (fun p hp => rfl)
    intro p hp
    simp only [sub_zero,jet,Function.iterate_succ_apply']
    rfl
  obtain ⟨Q1,hQ1,hQ1eq,hQ10⟩ := MiscBGA.gtContN52_jointNormalized
    (f := fun p => jet r (i+1) p-jet r (i+1) (p.1,0)) hab.le hb hT hNr.2.1
    (by intro u hu; simp) (fun u hu V hV => hNr.2.2 (u,V) ⟨hu,hV⟩)
      (e := ((i:ℝ)+1)*β+1+δ₁)
  obtain ⟨Q2,hQ2,hQ2eq,hQ20⟩ := MiscBGA.gtContN52_jointNormalized
    (f := fun p => jet (fun q => Real.log (Ω2 q)) i p-jet (fun q => Real.log (Ω2 q)) i (p.1,0)) hab.le hb hT hNω.2.1
    (by intro u hu; simp) (fun u hu V hV => hNω.2.2 (u,V) ⟨hu,hV⟩)
      (e := (i:ℝ)*β+δ₂)
  have hRem := remainderJets_normalC1 ordConnected_Icc ordConnected_Icc hIn hJn h0 hs hrpos hik
  obtain ⟨Q3,hQ3,hQ3eq,hQ30⟩ := MiscBGA.gtContN52_jointQ3 (f := mψ i) hab.le hT
    (hweight (2*((i:ℝ)+1)*β)) (hweightp (2*((i:ℝ)+1)*β)) hRem.2.2.1
    (fun u hu => (remainderJets_zero k I D φ (by omega : i ≤ k) u).2)
    (fun u hu => (remainderJets_zero k I D φ hik u).2)
    (fun u hu V hV => hRem.2.2.2 (u,V) ⟨hu,hV⟩)
  have hQ4exists : ∃ Q4 : ℝ × ℝ → ℝ, Continuous Q4 ∧
      (∀ p ∈ D, 0 < p.2 →
        Q4 p=((∫ t in (0:ℝ)..p.2, (ψ (i+1) (p.1,t))^2)+
          (∫ s in p.1..b, ∫ t in (0:ℝ)..p.2, |s|⁻¹*(ψ (i+1) (s,t))^2))/
          (p.2^2*|p.1|^(2*((i:ℝ)+1)*β))) ∧
      (∀ u ∈ I, Q4 (u,0)=0) := by
    by_cases hitop : i+1=k
    · rw [hitop,show (i:ℝ)+1=(k:ℝ) by exact_mod_cast hitop]
      exact htop.2
    · have hir : i+2 ≤ k := by omega
      have hRem' := (remainderJets_normalC1 ordConnected_Icc ordConnected_Icc hIn hJn h0 hs hrpos hir).1
      obtain ⟨q,hq,hqeq,hq0⟩ := MiscBGA.gtContN52_jointQuotient (f := ψ (i+1)) hab.le hT hRem'.2.1
        (fun u hu => (remainderJets_zero k I D φ hik u).1)
        (fun u hu V hV => hRem'.2.2 (u,V) ⟨hu,hV⟩)
      have hrel : ∀ p ∈ D, ψ (i+1) p=p.2*q p := by
        intro p hp
        by_cases hz : p.2=0
        · have he : ψ (i+1) p=0 := by
            simpa only [← hz] using (remainderJets_zero k I D φ hik p.1).1
          rw [he,hz,zero_mul]
        · rw [hqeq p hp (lt_of_le_of_ne hp.2.1 (Ne.symm hz))]
          field_simp
      exact MiscBGA.gtContN52_jointQ4 hab.le hb
        (hweight (2*((i:ℝ)+1)*β)) (hweightp (2*((i:ℝ)+1)*β)) hq hrel
  obtain ⟨Q4,hQ4,hQ4eq,hQ40⟩ := hQ4exists
  refine ⟨Q1,Q2,Q3,Q4,hQ1,hQ2,hQ3,hQ4,?_,?_⟩
  · intro p hp hV
    exact ⟨hQ1eq p hp hV,hQ2eq p hp hV,hQ3eq p hp hV,hQ4eq p hp hV⟩
  · intro u hu
    exact ⟨hQ10 u hu,hQ20 u hu,hQ30 u hu,hQ40 u hu⟩

end CriticalCollapse.ExtOwnerD
