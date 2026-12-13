module

public import CriticalCollapse.Proofs.Pa236.Preliminary
public import CriticalCollapse.Proofs.Pa236.LapseJets
public import CriticalCollapse.Proofs.Pa236.Mixed

@[expose] public section
namespace CriticalCollapse.Pa236
open Set

/-- Graph node P52G-PA (P52-GAPS L60–75): P1–P4 from A1–A2 and the
source edge jets, with a single coefficient and threshold chosen before
both bootstrap exponents and the auxiliary solution. This analytic export
uses the bottom mixed identities obtained by differentiating the source
jet matching; the development-level export discharges these inputs. -/
theorem p52gPa_of_bottomJets
    (k : ℕ) (hk : 2 ≤ k) (Λ w C : ℝ) (hw : 0 < w) (hC : 1 ≤ C) :
    ∃ C_PA U : ℝ, 0 < C_PA ∧ C+1 ≤ C_PA ∧ Real.exp 1*C ≤ C_PA ∧
      0 < U ∧ U ≤ 1/2 ∧
      ∀ (δ₁ δ₂ γ κ a ε T : ℝ), 0 ≤ δ₁ → 0 ≤ δ₂ → γ ≤ δ₁ →
      0 < ε → a ≤ -ε → |a| ≤ U → 0 < T → T ≤ 1 →
      ∀ (B D : Set (ℝ × ℝ)) (r ra Ω2 Ω2a φa : ℝ × ℝ → ℝ),
      IsDoubleNullSolution k Λ D Ω2a ra φa →
      D ⊆ closure (interior D) →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, (u,V) ∈ D) →
      (∀ u ∈ Icc a (-ε), ∀ i ≤ k,
        ((partialV D)^[i] ra) (u,0) = ((partialV B)^[i] r) (u,0)) →
      (∀ u ∈ Icc a (-ε), ∀ i ≤ k-1,
        partialU D ((partialV D)^[i] ra) (u,0) =
          partialU B ((partialV B)^[i] r) (u,0)) →
      (∀ u ∈ Icc a (-ε), |r (u,0)+u/2| ≤ C*|u|^(w+1)) →
      (∀ u ∈ Icc a (-ε), |partialU B r (u,0)+1/2| ≤ C*|u|^w) →
      (∀ u ∈ Icc a (-ε),
        |partialV B r (u,0) - (κ/2)*|u|^(w+1)| ≤ C*|u|^(w+1)*|u|^γ) →
      (∀ u ∈ Icc a (-ε), ∀ i ≤ k,
        |((partialV B)^[i] r) (u,0)| ≤ C*|u|^((i : ℝ)*w+1)) →
      (∀ u ∈ Icc a (-ε), 0 < Ω2 (u,0)) →
      (∀ u ∈ Icc a (-ε),
        C⁻¹*|u|^(w-1) ≤ Ω2 (u,0) ∧ Ω2 (u,0) ≤ C*|u|^(w-1)) →
      (∀ u ∈ Icc a (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
        |((partialV B)^[j] (fun p => Real.log (Ω2 p))) (u,0)| ≤
          C*|u|^((j : ℝ)*w)) →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV D)^[i+1] ra) (u,V) - ((partialV B)^[i+1] r) (u,0)| ≤
          V*|u|^(((i : ℝ)+1)*w+1+δ₁)) →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV D)^[i] (fun p => Real.log (Ω2a p))) (u,V) -
          ((partialV B)^[i] (fun p => Real.log (Ω2 p))) (u,0)| ≤
            V*|u|^((i : ℝ)*w+δ₂)) →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
        |partialV D ra (u,V) - (κ/2)*|u|^(w+1)| ≤ C_PA*|u|^(w+1)*|u|^γ ∧
        |ra (u,V)+u/2| ≤ C_PA*|u|^(w+1) ∧
        |u|/4 ≤ ra (u,V) ∧ ra (u,V) ≤ |u| ∧
        (∀ i ≤ k-1,
          |((partialV D)^[i+1] ra) (u,V)| ≤ C_PA*|u|^(((i : ℝ)+1)*w+1) ∧
          |((partialV D)^[i] ra) (u,V) - ((partialV B)^[i] r) (u,0)| ≤
            C_PA*V*|u|^(((i : ℝ)+1)*w+1)) ∧
        (C_PA⁻¹*|u|^(w-1) ≤ Ω2a (u,V) ∧ Ω2a (u,V) ≤ C_PA*|u|^(w-1)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
          |((partialV D)^[j] (fun p => Real.log (Ω2a p))) (u,V)| ≤
            C_PA*|u|^((j : ℝ)*w)) ∧
        |partialU D ra (u,V)+1/2| ≤ C_PA*|u|^w ∧
        (∀ i ≤ k-1,
          |partialU D ((partialV D)^[i] ra) (u,V) -
            partialU B ((partialV B)^[i] r) (u,0)| ≤
              C_PA*V*|u|^(((i : ℝ)+1)*w)) := by
  obtain ⟨A,hA,hjetsΩ⟩ := p52gPa_lapse_jets k C hC
  obtain ⟨U,hU,hU1,h123⟩ := p52gPa_preliminary123_of_bottomJets k hk w C hw hC
  let M := |Λ|/2*(2:ℝ)^k*A*(C+1)
  let C_PA := max (2*C+1) (max (Real.exp 1*C) (C+M))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hc1 : 2*C+1 ≤ C_PA := le_max_left _ _
  have hc2 : Real.exp 1*C ≤ C_PA := (le_max_left _ _).trans (le_max_right _ _)
  have hc3 : C+M ≤ C_PA := (le_max_right _ _).trans (le_max_right _ _)
  have hc4 : C+1 ≤ C_PA := (by linarith : C+1 ≤ 2*C+1).trans hc1
  have hc5 : M ≤ C_PA := (by linarith : M ≤ C+M).trans hc3
  refine ⟨C_PA,U,lt_of_lt_of_le (by linarith : 0 < 2*C+1) hc1,hc4,hc2,hU,hU1,?_⟩
  intro δ₁ δ₂ γ κ a ε T hδ₁ hδ₂ hγδ hε ha haU hT hT1 B D r ra Ω2 Ω2a φa
    hs hcl htrace hjets hmixed h5 h6 h7 h8 hΩ h10 h12 hA1 hA2
  have hp := h123 δ₁ δ₂ γ κ a ε T hδ₁ hδ₂ hγδ hε ha haU hT hT1
    B D r ra Ω2 Ω2a hs.2.1 hs.2.2.2.1 htrace hjets h5 h7 h8 hΩ h10 h12
    (fun u hu v hv => hs.2.2.2.2.2.1 (u,v) (htrace u hu v hv)) hA1 hA2
  intro u hu V hV
  have hV0 : 0 ≤ V := hV.1
  obtain ⟨hp1,hp1b,hrlo,hrhi,hp2,hp3,hlog⟩ := hp u hu V hV
  have hu0 : u < 0 := by linarith [hu.2]
  have hx : 0 < |u| := abs_pos.mpr hu0.ne
  have hΩjets := hjetsΩ D Ω2a hs.2.1 hs.2.2.1 hs.2.2.2.2.2.1 u T |u| w hT hx
    (htrace u hu) (fun v hv => (hp u hu v hv).2.2.2.2.2.1.2)
    (fun j hj hjk v hv => (hp u hu v hv).2.2.2.2.2.2 j hj hjk)
  have hrjets : ∀ j ≤ k-1, ∀ v ∈ Icc 0 T,
      |((partialV D)^[j] ra) (u,v)| ≤ (C+1)*|u| *(|u|^w)^j := by
    intro j hj v hv
    obtain ⟨_,_,hl,hh,hder,_,_⟩ := hp u hu v hv
    cases j with
    | zero =>
      simp only [Function.iterate_zero_apply,pow_zero,mul_one]
      have hrnonneg : 0 ≤ ra (u,v) := by linarith [hx.le]
      rw [abs_of_nonneg hrnonneg]
      exact hh.trans (by nlinarith [hx.le])
    | succ j =>
      have hb := (hder j (by omega)).1
      have he : |u|^(((j : ℝ)+1)*w+1) = |u| *(|u|^w)^(j+1) := by
        rw [Real.rpow_add hx,Real.rpow_one,← Real.rpow_mul_natCast hx.le]
        push_cast
        ring_nf
      rw [he] at hb
      simpa only [mul_assoc] using hb
  have hmix : ∀ i ≤ k-1,
      |partialU D ((partialV D)^[i] ra) (u,V) -
        partialU B ((partialV B)^[i] r) (u,0)| ≤ M*V*|u|^(((i : ℝ)+1)*w) := by
    intro i hi
    have hm := p52gPa_mixed_increment hT hs hcl (htrace u hu) hx hΩjets hrjets hi hV
    rw [hmixed u hu i hi] at hm
    apply hm.trans
    have hpow : (2:ℝ)^i ≤ (2:ℝ)^k := pow_le_pow_right₀ (by norm_num) (by omega)
    dsimp only [M]
    gcongr
  have hdu : |partialU D ra (u,V)+1/2| ≤ (C+M)*|u|^w := by
    have hm := hmix 0 (by omega)
    simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_add,one_mul] at hm
    calc
      |partialU D ra (u,V)+1/2| =
          |(partialU D ra (u,V)-partialU B r (u,0)) + (partialU B r (u,0)+1/2)| := by congr 1; ring
      _ ≤ |partialU D ra (u,V)-partialU B r (u,0)| + |partialU B r (u,0)+1/2| := abs_add_le _ _
      _ ≤ M*1*|u|^w + C*|u|^w := add_le_add (hm.trans (by gcongr; exact hV.2.trans hT1)) (h6 u hu)
      _ = _ := by ring
  refine ⟨hp1.trans (by gcongr),hp1b.trans (by gcongr),hrlo,hrhi,?_,?_,?_,hdu.trans (by gcongr),?_⟩
  · intro i hi
    exact ⟨((hp2 i hi).1).trans (by gcongr),((hp2 i hi).2).trans (by gcongr)⟩
  · constructor
    · apply le_trans _ hp3.1
      gcongr
    · exact hp3.2.trans (by gcongr)
  · intro j hj hjk
    exact (hlog j hj hjk).trans (by gcongr)
  · intro i hi
    exact (hmix i hi).trans (by gcongr)

end CriticalCollapse.Pa236
