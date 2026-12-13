module

public import CriticalCollapse.Proofs.NonColl.SeamC23DominatedRows
public import CriticalCollapse.Proofs.NonColl.SeamSliceDomination

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4).
On a positive-radius band in the corrected chart, all C23 open-side rows
and the first-order bounds yield one interval-integrable dominator for
the four commuted scalar and lapse kernels on both sides. The slice may
move and the estimate applies to its characteristic indicator. -/
theorem seamC3S1_correctedC23SliceDominators
    {S T band : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {curveU : ℝ → ℝ}
    {Λ a m C r₀ uLo uHi wLo wHi cLo cHi x₀ y₀ C₀ : ℝ}
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hr₀ : 0 < r₀)
    (huLo : 0 < uLo) (hwLo : 0 < wLo) (hcLo : 0 < cLo)
    (hBox : ∀ q ∈ band, |q.1| ∈ Icc uLo uHi ∧ |q.2| ∈ Icc wLo wHi ∧
      |curveU q.2| ∈ Icc cLo cHi ∧ r₀ ≤ r q)
    (hSide : ∀ D ∈ ({S,T} : Set (Set (ℝ × ℝ))),
      IsDoubleNullSolution 3 Λ D Ω r φ ∧ (∀ q ∈ D, 0 < r q) ∧ D ⊆ closure (interior D))
    (hFirst : ∀ D ∈ ({S,T} : Set (Set (ℝ × ℝ))), ∀ q ∈ D ∩ band,
      let U := partialU D
      let V := partialV D
      |r q| ≤ C₀ ∧ |Ω q| ≤ C₀ ∧ |U r q| ≤ C₀ ∧ |V r q| ≤ C₀ ∧
        |U φ q| ≤ C₀ ∧ |V φ q| ≤ C₀ ∧ |V (fun p => Real.log (Ω p)) q| ≤ C₀) :
    let L := fun p => Real.log (Ω p)
    (∀ D ∈ ({S,T} : Set (Set (ℝ × ℝ))), ∀ q ∈ D,
      let Dᵤ := partialU D
      let V := partialV D
      let U := |q.1|
      let W := |q.2|
      let T := |curveU q.2|
      |V (V r) q| ≤ C*(U^(2*a+3) + U^(a+2)*W^(m-1)*T^(-(1/2):ℝ) + W^(2*m-2)) ∧
      |Real.sqrt (r q) * V (V φ) q| ≤ C*(W^(m-2) + U^(2*a+5/2)) ∧
      |Dᵤ (V (V φ)) q| ≤ C*(U^(-(3/2):ℝ)*W^(m-2) + U^(2*a+1)) ∧
      |Dᵤ (V L) q| ≤ C*(U^a + W^(m-1)*U^(-(3/2):ℝ)) ∧
      |Dᵤ (Dᵤ (V r)) q| ≤ C*(U^a) ∧
      |Dᵤ (V (V r)) q| ≤ C*(U^(2*a+2) + U^(a+1)*W^(m-1)*T^(-(1/2):ℝ)) ∧
      |Dᵤ (V (V L)) q| ≤ C*(U^(2*a+1) + U^(-(3/2):ℝ)*W^(m-2)) ∧
      |V (V L) q| ≤ C*(U^(2*a+2) + W^(m-2)*T^(-(1/2):ℝ)) ∧
      |V (V (V r)) q| ≤ C*(U^(3*a+4) + U^(a+2)*W^(m-2)*T^(-(1/2):ℝ) + W^(2*m-3)) ∧
      |Real.sqrt (r q) * V (V (V φ)) q| ≤ C*(U^(3*a+7/2) + W^(m-3) + W^(m-2)*T^(-(1/2):ℝ)*U^(a+3/2)) ∧
      |V (V (V L)) q| ≤ C*(U^(3*a+3) + W^(m-2)*T^(-(1/2):ℝ) + W^(m-3)*U^(-(1/2):ℝ)) ∧
      |V (V (V (V r))) q| ≤ C*(U^(4*a+5) + U^(a+2)*W^(m-2)*T^(-(1/2):ℝ) + W^(m-3))) →
    ∃ K ≥ 0, IntervalIntegrable (fun _ : ℝ => K) volume x₀ y₀ ∧
    ∀ D ∈ ({S,T} : Set (Set (ℝ × ℝ))),
      let U := partialU D
      let V := partialV D
      let M := U (V φ)
      let H := U (V r)
      let G₂ := fun p => (-3 * V r p * M p - H p * V φ p -
        V (V r) p * U φ p) / (2 * Real.sqrt (r p))
      let N₂ := fun p => -(U φ p * V (V φ) p + M p * V φ p) + Λ / 2 * V Ω p
      let G₃ := fun p => (-5 * V r p * V M p - 4 * V (V r) p * M p -
        2 * H p * V (V φ) p - V H p * V φ p - V (V (V r)) p * U φ p) /
          (2 * Real.sqrt (r p))
      let N₃ := fun p => -(U φ p * V (V (V φ)) p + 2 * M p * V (V φ) p +
        V M p * V φ p) + Λ / 2 * V (V Ω) p
      ∀ x y z : ℝ, (∀ s ∈ Ioc x y, (s,z) ∈ D ∩ band) →
        ∀ s : ℝ,
          ‖(Ioc x y).indicator (fun t => G₂ (t,z)) s‖ ≤ K ∧
          ‖(Ioc x y).indicator (fun t => N₂ (t,z)) s‖ ≤ K ∧
          ‖(Ioc x y).indicator (fun t => G₃ (t,z)) s‖ ≤ K ∧
          ‖(Ioc x y).indicator (fun t => N₃ (t,z)) s‖ ≤ K := by
  intro L hWeighted
  obtain ⟨M,hM,hLocal⟩ := seamC3S1_correctedC23LocalDomination hC hr₀ huLo hwLo hcLo hBox hWeighted
  let C₁ := max C₀ (max M (Real.sqrt C₀*M))
  have hC₁ : 0 ≤ C₁ := hC₀.trans (le_max_left _ _)
  have rawJets (D : Set (ℝ × ℝ)) (hD : D ∈ ({S,T} : Set (Set (ℝ × ℝ)))) :=
    seamC3S1_compactJetBounds (hSide D hD).1 (hSide D hD).2.1 (hSide D hD).2.2
      (K := D ∩ band) inter_subset_left hr₀ hC₁ (by
        intro p hp
        obtain ⟨hr,hΩ,hu,hv,hφu,hφv,hLv⟩ := hFirst D hD p hp
        obtain ⟨_,hφ₂,_,_,_,_,_,hL₂,_,hφ₃,_,_⟩ := hLocal D hD p hp
        have hlow (x : ℝ) (hx : x ≤ C₀) : x ≤ C₁ := hx.trans (le_max_left _ _)
        have hR : r p ≤ C₀ := (le_abs_self _).trans hr
        have weighted (x : ℝ) (hx : |x| ≤ M) : |Real.sqrt (r p)*x| ≤ C₁ := by
          rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
          exact (mul_le_mul (Real.sqrt_le_sqrt hR) hx (abs_nonneg _) (Real.sqrt_nonneg _)).trans
            ((le_max_right M (Real.sqrt C₀*M)).trans (le_max_right _ _))
        exact ⟨(hBox p hp.2).2.2.2,hlow _ hr,hlow _ hΩ,hlow _ hu,hlow _ hv,hlow _ hφu,
          hlow _ hφv,hlow _ hLv,hL₂.trans ((le_max_left _ _).trans (le_max_right _ _)),
          weighted _ hφ₂,weighted _ hφ₃⟩)
  have onSide (D : Set (ℝ × ℝ)) (hD : D ∈ ({S,T} : Set (Set (ℝ × ℝ)))) := by
    have hJets := Classical.choose_spec (rawJets D hD)
    exact seamC3S1_compactSliceDominators (Λ := Λ) (a := x₀) (b := y₀) hr₀ hJets.1
      (fun p hp => (hBox p hp.2).2.2.2) hJets.2
  obtain ⟨Cₛ,hCₛ,_,hLeft⟩ := onSide S (by simp)
  obtain ⟨Cₜ,hCₜ,_,hRight⟩ := onSide T (by simp)
  refine ⟨max Cₛ Cₜ,hCₛ.trans (le_max_left _ _),intervalIntegrable_const,?_⟩
  intro D hD U V M H G₂ N₂ G₃ N₃ x y z hSlice s
  rcases show D = S ∨ D = T by simpa only [mem_insert_iff,mem_singleton_iff] using hD with rfl | rfl
  · obtain ⟨h₂,hn₂,h₃,hn₃⟩ := hLeft x y z hSlice s
    exact ⟨h₂.trans (le_max_left _ _),hn₂.trans (le_max_left _ _),
      h₃.trans (le_max_left _ _),hn₃.trans (le_max_left _ _)⟩
  · obtain ⟨h₂,hn₂,h₃,hn₃⟩ := hRight x y z hSlice s
    exact ⟨h₂.trans (le_max_right _ _),hn₂.trans (le_max_right _ _),
      h₃.trans (le_max_right _ _),hn₃.trans (le_max_right _ _)⟩

end CriticalCollapse.NonColl
