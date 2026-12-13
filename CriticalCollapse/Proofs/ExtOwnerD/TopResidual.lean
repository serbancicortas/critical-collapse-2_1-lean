module

public import CriticalCollapse.Proofs.ExtOwnerD.NormalRegularity

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- The part of the order-(n+1) scalar transport source excluding its
principal scalar jet, from m-phi in and the
residual R of L346–351. It is the expanded undivided wave equation,
with the principal coefficient -(partialU r)/(2r) separated. -/
noncomputable def topScalarRemainder (I : Set ℝ) (D : Set (ℝ × ℝ))
    (r φ : ℝ × ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  let jet := fun f i => ((partialV D)^[i] f) p;
  let mix := fun f i => Cm232.mixedV I D i f p;
  -(jetTail n (mix r) (fun j => jet φ (j+1))+
    Bnc04b.auxiliaryJetProduct n (fun j => jet r (j+1)) (mix φ)+
    2*jetTail n (jet r) (fun j => mix φ (j+1))) / (r p)

/-- Graph node P52P-N: the actual
lower-order scalar transport source has a jointly continuous normal
derivative. The only top derivative used is the next mixed scalar jet
provided by F2; no normal derivative of the highest pure scalar is used. -/
theorem topScalarRemainder_normalC1 {k n : ℕ} {Λ : ℝ} {I J : Set ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hIn : I.Nontrivial) (hJn : J.Nontrivial)
    (hs : IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ)
    (hrpos : ∀ p ∈ I ×ˢ J, 0 < r p) (hn : n+1 ≤ k) :
    ∃ R_V : ℝ × ℝ → ℝ,
      NormalC1 I J (topScalarRemainder I (I ×ˢ J) r φ n) R_V := by
  classical
  let D := I ×ˢ J
  let Reg := fun f : ℝ × ℝ → ℝ => ∃ df, NormalC1 I J f df
  have reg_mul {f g : ℝ × ℝ → ℝ} (hf : Reg f) (hg : Reg g) : Reg (fun p => f p*g p) := by
    obtain ⟨df,hdf⟩ := hf
    obtain ⟨dg,hdg⟩ := hg
    exact ⟨_,hdf.mul hdg⟩
  have reg_add {f g : ℝ × ℝ → ℝ} (hf : Reg f) (hg : Reg g) : Reg (fun p => f p+g p) := by
    obtain ⟨df,hdf⟩ := hf
    obtain ⟨dg,hdg⟩ := hg
    exact ⟨_,hdf.add hdg⟩
  have reg_const {f : ℝ × ℝ → ℝ} (hf : Reg f) (c : ℝ) : Reg (fun p => c*f p) := by
    obtain ⟨df,hdf⟩ := hf
    exact ⟨_,hdf.const_mul c⟩
  have reg_sum {s : Finset ℕ} {f : ℕ → ℝ × ℝ → ℝ}
      (hf : ∀ i ∈ s, Reg (f i)) : Reg (fun p => ∑ i ∈ s, f i p) := by
    let df := fun i => if hi : i ∈ s then (hf i hi).choose else (fun _ => 0)
    have hdf : ∀ i ∈ s, NormalC1 I J (f i) (df i) := by
      intro i hi
      dsimp only [df]
      rw [dite_eq_left hi]
      exact (hf i hi).choose_spec
    exact ⟨_,normalC1_sum s hdf⟩
  have reg_prod (i : ℕ) (f g : ℕ → ℝ × ℝ → ℝ)
      (hf : ∀ j ≤ i, Reg (f j)) (hg : ∀ j ≤ i, Reg (g j)) :
      Reg (fun p => Bnc04b.auxiliaryJetProduct i (fun j => f j p) (fun j => g j p)) := by
    apply reg_sum
    intro j hj
    have hj' : j ≤ i := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
    have hh := reg_const (reg_mul (hf j hj') (hg (i-j) (Nat.sub_le _ _))) (i.choose j:ℝ)
    obtain ⟨df,hdf⟩ := hh
    exact ⟨df,hdf.congr (by intro p hp; ring) (fun p hp => rfl)⟩
  have reg_tail (i : ℕ) (f g : ℕ → ℝ × ℝ → ℝ)
      (hf : ∀ j ∈ Finset.range i, Reg (f (j+1)))
      (hg : ∀ j ∈ Finset.range i, Reg (g (i-(j+1)))) :
      Reg (fun p => jetTail i (fun j => f j p) (fun j => g j p)) := by
    apply reg_sum
    intro j hj
    have hh := reg_const (reg_mul (hf j hj) (hg j hj)) (i.choose (j+1):ℝ)
    obtain ⟨df,hdf⟩ := hh
    exact ⟨df,hdf.congr (by intro p hp; ring) (fun p hp => rfl)⟩
  have hIU := Calc.uniqueDiffOn_of_ordConnected hI hIn
  have rr (i : ℕ) (hi : i ≤ k) : Reg ((partialV D)^[i] r) := by
    exact ⟨_,normalC1_of_contDiffOn hs.2.1
      (Calc.contDiffOn_iterate_partialV hs.2.1 i 1 (hs.2.2.2.1.of_le (by norm_cast; omega)))⟩
  have rf (i : ℕ) (hi : i+1 ≤ k) : Reg ((partialV D)^[i] φ) := by
    exact ⟨_,normalC1_of_contDiffOn hs.2.1
      (Calc.contDiffOn_iterate_partialV hs.2.1 i 1 (hs.2.2.2.2.1.of_le (by norm_cast; omega)))⟩
  have mr (i : ℕ) (hi : i+1 ≤ k) : Reg (Cm232.mixedV I D i r) := by
    have hri : ContDiffOn ℝ (i+2:ℕ) r D := hs.2.2.2.1.of_le (by norm_cast; omega)
    have hnr : ContDiffOn ℝ 2 ((partialV D)^[i] r) D :=
      Calc.contDiffOn_iterate_partialV hs.2.1 i 2 (by
        convert hri using 1
        congr 1
        omega)
    have hh := normalC1_of_contDiffOn hs.2.1 (Calc.contDiffOn_partialU hs.2.1 hnr)
    exact ⟨_,hh.congr
      (fun p hp => Cm232.mixedV_eq_partialU hIU hs.2.1 (hri.of_le (by norm_cast; omega)) hp)
      (fun p hp => rfl)⟩
  have mf (i : ℕ) (hi : i+1 ≤ k) : Reg (Cm232.mixedV I D i φ) :=
    ⟨_,scalar_mixed_normalC1 hI hJ hIn hJn hs hrpos hi⟩
  have hS1 : Reg (fun p => jetTail n
      (fun i => Cm232.mixedV I D i r p) (fun i => ((partialV D)^[i+1] φ) p)) := by
    apply reg_tail
    · intro j hj; exact rf (n-(j+1)+1) (by have := Finset.mem_range.mp hj; omega)
    · intro j hj; exact mr (j+1) (by have := Finset.mem_range.mp hj; omega)
  have hS2 : Reg (fun p => Bnc04b.auxiliaryJetProduct n
      (fun i => ((partialV D)^[i+1] r) p) (fun i => Cm232.mixedV I D i φ p)) := by
    apply reg_prod
    · intro j hj; exact rr (j+1) (by omega)
    · intro j hj; exact mf j (by omega)
  have hS3 : Reg (fun p => jetTail n
      (fun i => ((partialV D)^[i] r) p) (fun i => Cm232.mixedV I D (i+1) φ p)) := by
    apply reg_tail
    · intro j hj; exact mf (n-(j+1)+1) (by have := Finset.mem_range.mp hj; omega)
    · intro j hj; exact rr (j+1) (by have := Finset.mem_range.mp hj; omega)
  obtain ⟨dr,hdr⟩ := rr 0 (Nat.zero_le _)
  have hrinv : Reg (fun p => (r p)⁻¹) := ⟨_,hdr.inv (fun p hp => (hrpos p hp).ne')⟩
  obtain ⟨dR,hR⟩ := reg_mul (reg_const (reg_add (reg_add hS1 hS2) (reg_const hS3 2)) (-1)) hrinv
  exact ⟨dR,hR.congr (by intro p hp; dsimp [topScalarRemainder,D]; ring) (fun p hp => rfl)⟩

end CriticalCollapse.ExtOwnerD
