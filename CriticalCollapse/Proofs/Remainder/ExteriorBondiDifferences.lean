module

public import CriticalCollapse.Proofs.Remainder.BondiPrimary
public import CriticalCollapse.Proofs.Remainder.BondiJetRealization

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXT-BD2, EXTE-CLOSE §§5.2–5.3: all six actual radial
difference families from the indicated primary source estimates.
Both image intervals and both radii are retained. The coefficient is
chosen before the slice, fields, epsilon and label. This is an analytic
source-estimate reduction, not an instantiation of graph suppliers. -/
theorem extBd2_slice_from_estimates {C M L : ℝ} (hC : 0 < C) (hM : 0 ≤ M) :
    ∃ K > 0, ∀ x t α ε w : ℝ,
      0 < x → x ≤ 1 → 0 < t → t ≤ 1 → α ≤ 2 → 0 ≤ ε → ε ≤ w →
      ∀ I J JE : Set ℝ, UniqueDiffOn ℝ I → UniqueDiffOn ℝ J → UniqueDiffOn ℝ JE →
      I ⊆ Icc (0:ℝ) 1 →
      ∀ R f Ω Φ γ g N RE fE ΩE ΦE γE gE NE : ℝ → ℝ,
      MapsTo R I J → MapsTo RE I JE →
      ContDiffOn ℝ 2 R I → ContDiffOn ℝ 2 RE I →
      ContDiffOn ℝ 3 Φ J → ContDiffOn ℝ 3 ΦE JE →
      ContDiffOn ℝ 3 γ J → ContDiffOn ℝ 3 γE JE →
      ContDiffOn ℝ 3 g J → ContDiffOn ℝ 3 gE JE →
      EqOn (Φ ∘ R) f I → EqOn (ΦE ∘ RE) fE I →
      (∀ v ∈ I, γ (R v) = Ω v/derivWithin R I v) →
      (∀ v ∈ I, γE (RE v) = ΩE v/derivWithin RE I v) →
      (∀ ρ ∈ J, derivWithin γ J ρ = γ ρ*ρ*(derivWithin Φ J ρ)^2) →
      (∀ ρ ∈ JE, derivWithin γE JE ρ = γE ρ*ρ*(derivWithin ΦE JE ρ)^2) →
      (∀ ρ ∈ J, derivWithin g J ρ = L*ρ*γ ρ) →
      (∀ ρ ∈ JE, derivWithin gE JE ρ = L*ρ*γE ρ) →
      (∀ ρ ∈ J, derivWithin N J ρ = (g ρ*derivWithin Φ J ρ/2-N ρ)/(2*ρ)) →
      (∀ ρ ∈ JE, derivWithin NE JE ρ = (gE ρ*derivWithin ΦE JE ρ/2-NE ρ)/(2*ρ)) →
      let s : Fin 8 → ℝ := ![x,x*t,x*t^2,t/x,t,t^2,1/x,1]
      let y : ℝ → Fin 8 → ℝ := fun v =>
        ![R v,derivWithin R I v,iteratedDerivWithin 2 R I v,Ω v,
          derivWithin f I v,iteratedDerivWithin 2 f I v,N (R v),g (R v)]
      let yE : ℝ → Fin 8 → ℝ := fun v =>
        ![RE v,derivWithin RE I v,iteratedDerivWithin 2 RE I v,ΩE v,
          derivWithin fE I v,iteratedDerivWithin 2 fE I v,NE (RE v),gE (RE v)]
      (∀ v ∈ I, (∀ i, |y v i| ≤ C*s i) ∧ (∀ i, |yE v i| ≤ C*s i) ∧
        s 0/C ≤ y v 0 ∧ s 1/C ≤ y v 1 ∧ s 0/C ≤ yE v 0 ∧ s 1/C ≤ yE v 1) →
      (∀ v ∈ I,
        |yE v 0-y v 0| ≤ M*w*x*t ∧
        |yE v 1-y v 1| ≤ M*w*x*t ∧
        |yE v 2-y v 2| ≤ M*w*x*t^2 ∧
        |yE v 3-y v 3| ≤ M*w*t/x ∧
        |yE v 4-(1-ε)*y v 4| ≤ M*w*t ∧
        |yE v 5-(1-ε)*y v 5| ≤ M*w*t^2 ∧
        |yE v 6-(1-ε)*y v 6| ≤ M*w*x^(1-α) ∧
        |yE v 7-y v 7| ≤ M*w*(x^2+v*t)) →
      ∀ v ∈ I,
        (∀ i ≤ 2, |iteratedDerivWithin i γE JE (RE v)-iteratedDerivWithin i γ J (R v)| ≤
          K*w/x^(2+i)) ∧
        |gE (RE v)-g (R v)| ≤ K*w*(x^2+v*t) ∧
        (∀ j ∈ Icc (1:ℕ) 2,
          |iteratedDerivWithin j gE JE (RE v)-iteratedDerivWithin j g J (R v)| ≤ K*w/x^j) ∧
        (∀ j ∈ Icc (1:ℕ) 2,
          |iteratedDerivWithin j ΦE JE (RE v)-(1-ε)*iteratedDerivWithin j Φ J (R v)| ≤ K*w/x^j) ∧
        |NE (RE v)-(1-ε)*N (R v)| ≤ K*w*x^(1-α) ∧
        |derivWithin NE JE (RE v)-(1-ε)*derivWithin N J (R v)| ≤ K*w/x^2 := by
  obtain ⟨B,hB,H⟩ := bondiJetMap_from_primary (L := L) hC hM
  let K := 1+B+M
  have hK : 0 < K := by dsimp [K]; positivity
  have hBK : B ≤ K := by dsimp [K]; linarith
  have hMK : M ≤ K := by dsimp [K]; linarith
  refine ⟨K,hK,?_⟩
  intro x t α ε w hx hx1 ht ht1 hα hε hεw I J JE hI hJ hJE hIr
    R f Ω Φ γ g N RE fE ΩE ΦE γE gE NE hmap hmapE hR hRE hΦ hΦE hγ hγE hg hgE
    hpull hpullE hval hvalE hγeq hγeqE hgeq hgeqE hNeq hNeqE s y yE hsize hdiff v hv
  obtain ⟨hy,hyE,hr,hA,hrE,hAE⟩ := hsize v hv
  obtain ⟨hdR,hdA,hdB,hdO,hdF,hdG,hdN,hdg⟩ := hdiff v hv
  obtain ⟨hm,hs⟩ := H x t α v ε w hx hx1 ht ht1 hα (hIr hv) hε hεw
    (y v) (yE v) hy hyE hr hA hrE hAE hdR hdA hdB hdO hdF hdG hdN hdg
  have hRv : derivWithin R I v ≠ 0 :=
    (lt_of_lt_of_le (div_pos (mul_pos hx ht) hC) hA).ne'
  have hREv : derivWithin RE I v ≠ 0 :=
    (lt_of_lt_of_le (div_pos (mul_pos hx ht) hC) hAE).ne'
  have hreal := bondiJetMap_realization hI hJ hv hmap hR hΦ hγ hg hRv hpull
    (hval v hv) hγeq hgeq hNeq
  have hrealE := bondiJetMap_realization hI hJE hv hmapE hRE hΦE hγE hgE hREv hpullE
    (hvalE v hv) hγeqE hgeqE hNeqE
  change bondiJetMap L (y v) = _ at hreal
  change bondiJetMap L (yE v) = _ at hrealE
  rw [hreal,hrealE] at hm hs
  have hw : 0 ≤ w := hε.trans hεw
  have lift {z : ℝ} {j : ℕ} (hz : |z| ≤ B*w/x^j) : |z| ≤ K*w/x^j :=
    hz.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBK hw) (by positivity))
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have hc : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases hc with rfl | rfl | rfl
    · simpa only [iteratedDerivWithin_zero,Nat.add_zero] using
        lift (j := 2) (by simpa using hm (0:Fin 8))
    · simpa only [iteratedDerivWithin_one] using
        lift (j := 3) (by simpa using hm (1:Fin 8))
    · exact lift (j := 4) (by simpa using hm (2:Fin 8))
  · apply hdg.trans
    have hbase : 0 ≤ w*(x^2+v*t) := by have := (hIr hv).1; positivity
    convert mul_le_mul_of_nonneg_right hMK hbase using 1 <;> ring
  · intro j hj
    have hc : j=1 ∨ j=2 := by obtain ⟨_,_⟩ := hj; omega
    rcases hc with rfl | rfl
    · simpa only [iteratedDerivWithin_one,pow_one] using
        lift (j := 1) (by simpa using hm (3:Fin 8))
    · exact lift (j := 2) (by simpa using hm (4:Fin 8))
  · intro j hj
    have hc : j=1 ∨ j=2 := by obtain ⟨_,_⟩ := hj; omega
    rcases hc with rfl | rfl
    · simpa only [iteratedDerivWithin_one,pow_one] using
        lift (j := 1) (by simpa using hs (5:Fin 8))
    · exact lift (j := 2) (by simpa using hs (6:Fin 8))
  · apply hdN.trans
    convert mul_le_mul_of_nonneg_right hMK
      (mul_nonneg hw (Real.rpow_nonneg hx.le (1-α))) using 1 <;> ring
  · exact lift (j := 2) (by simpa using hs (7:Fin 8))

end CriticalCollapse.Remainder
