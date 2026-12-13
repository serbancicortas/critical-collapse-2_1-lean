module

public import CriticalCollapse.Proofs.Gt36.BondiInverse

@[expose] public section

namespace CriticalCollapse.Gt36

open Set Calc

/-- Graph node GT-36, regularity equivalence on each compact Bondi chart
( and L.969). For a C^(k+1) radius with r_v>0,
classical C^k regularity of the double-null lapse and scalar is equivalent
to classical C^k regularity of gamma, gammabar and scalar in Bondi
coordinates, up to the closed boundary. The extra radius order is exactly
the chart order, and is shared by both sides of this equivalence. -/
theorem gt36_compact_regularity_iff {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {k : ℕ}
    (hD : UniqueDiffOn ℝ D) (hcompact : IsCompact D)
    (hsections : ∀ u : ℝ, ({v : ℝ | (u, v) ∈ D}).OrdConnected)
    (hr : ContDiffOn ℝ (k + 1 : ℕ) r D)
    (hv : ∀ p ∈ D, 0 < partialV D r p) :
    let B := bondiMap r
    let Bi := Function.invFunOn B D
    (ContDiffOn ℝ k Ω2 D ∧ ContDiffOn ℝ k φ D) ↔
      (ContDiffOn ℝ k (fun q => bondiGamma D Ω2 r (Bi q)) (B '' D) ∧
       ContDiffOn ℝ k (fun q => bondiGammabar D r (Bi q)) (B '' D) ∧
       ContDiffOn ℝ k (fun q => φ (Bi q)) (B '' D)) := by
  let B := bondiMap r
  let Bi := Function.invFunOn B D
  obtain ⟨hbij, hleft, _, hB, hBi⟩ := gt36_compact_chart hD hcompact hsections hr hv
  change LeftInvOn Bi B D at hleft
  have hmap : MapsTo Bi (B '' D) D := (surjOn_image B D).mapsTo_invFunOn
  have hBk : ContDiffOn ℝ k B D := hB.of_le (by exact_mod_cast Nat.le_succ k)
  have hBik : ContDiffOn ℝ k Bi (B '' D) := hBi.of_le (by exact_mod_cast Nat.le_succ k)
  have hrv : ContDiffOn ℝ k (partialV D r) D := contDiffOn_partialV hD hr
  have hru : ContDiffOn ℝ k (partialU D r) D := contDiffOn_partialU hD hr
  constructor
  · rintro ⟨hΩ, hφ⟩
    have hγ : ContDiffOn ℝ k (bondiGamma D Ω2 r) D :=
      hΩ.div hrv (fun p hp => (hv p hp).ne')
    have hb : ContDiffOn ℝ k (bondiGammabar D r) D := contDiffOn_const.mul hru
    exact ⟨hγ.comp hBik hmap, hb.comp hBik hmap, hφ.comp hBik hmap⟩
  · rintro ⟨hγ, _, hφ⟩
    have hγpull := hγ.comp hBk hbij.mapsTo
    have hφpull := hφ.comp hBk hbij.mapsTo
    refine ⟨(hγpull.mul hrv).congr ?_, hφpull.congr ?_⟩
    · intro p hp
      change Ω2 p = bondiGamma D Ω2 r (Bi (B p)) * partialV D r p
      rw [hleft hp]
      unfold bondiGamma
      rw [div_mul_cancel₀ _ (hv p hp).ne']
    · intro p hp
      change φ p = φ (Bi (B p))
      rw [hleft hp]

/-- Graph node GT-36, complete compact-chart regularity assembly
( and L.967–969). A frozen double-null
solution supplies the chart and all three C^k Bondi fields on its compact
region. The inverse and every field are regular on the full image,
including its zero-radius boundary. -/
theorem gt36_compact_bondi {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hcompact : IsCompact D)
    (hsections : ∀ u : ℝ, ({v : ℝ | (u, v) ∈ D}).OrdConnected)
    (hv : ∀ p ∈ D, 0 < partialV D r p) :
    let B := bondiMap r
    let Bi := Function.invFunOn B D
    BijOn B D (B '' D) ∧ LeftInvOn Bi B D ∧ RightInvOn Bi B (B '' D) ∧
    ContDiffOn ℝ (k + 1 : ℕ) B D ∧ ContDiffOn ℝ (k + 1 : ℕ) Bi (B '' D) ∧
    ContDiffOn ℝ k (fun q => bondiGamma D Ω2 r (Bi q)) (B '' D) ∧
    ContDiffOn ℝ k (fun q => bondiGammabar D r (Bi q)) (B '' D) ∧
    ContDiffOn ℝ k (fun q => φ (Bi q)) (B '' D) := by
  obtain ⟨hbij, hleft, hright, hB, hBi⟩ :=
    gt36_compact_chart hsol.2.1 hcompact hsections hsol.2.2.2.1 hv
  have hfields := (gt36_compact_regularity_iff (Ω2 := Ω2) (φ := φ)
    hsol.2.1 hcompact hsections hsol.2.2.2.1 hv).mp
    ⟨hsol.2.2.1, hsol.2.2.2.2.1⟩
  exact ⟨hbij, hleft, hright, hB, hBi, hfields⟩

end CriticalCollapse.Gt36
