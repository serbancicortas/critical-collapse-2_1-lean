module

public import CriticalCollapse.Proofs.MiscBGB.S2EndpointComplete

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Gt36

/-- Graph node S2-AT0-E (BDFAM-CLOSE §2.3) using the literal recorded
S2-C0 conclusion, including G1. The scalar-u estimate needed for the
radial-null endpoint row follows from S1 of the full RR-65-4 input.
Both suppliers keep their independent cone and epsilon cutoffs. -/
theorem s2At0E_of_recorded_predecessors {J : Type*} {n : ℕ} (hn : 4 ≤ n)
    {De : J → Set (ℝ × ℝ)} {Omega2e re phie : J → ℝ × ℝ → ℝ}
    {uIn Ve eps : J → ℝ} {inverseInterior : J → ℝ → ℝ} {Lambda : ℝ}
    (hAdmissible : ∀ j, 0 < eps j ∧ eps j < Elem.eps1 (uIn j))
    (hu : ∀ j, uIn j ≤ Elem.uEps (eps j) ∧ Elem.uEps (eps j) < 0)
    (hw : ∀ j, Ve j ≤ 0)
    (hsol : ∀ j, IsDoubleNullSolution 3 Lambda (De j) (Omega2e j) (re j) (phie j))
    (hi : ∀ j, De j ⊆ closure (interior (De j)))
    (hDomain : ∀ j, Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0 ⊆ De j) :
    let inverseChart : J → ℝ → ℝ := fun j => closedStripInverse (inverseInterior j)
    ∀
    (hS2C0 : ∃ U Cr Cru Cg C1 E : ℝ,
        0 < U ∧ 0 < Cr ∧ 0 < Cru ∧ 0 < Cg ∧ 0 < C1 ∧ 0 < E ∧ ∀ j,
        |uIn j| ≤ U → eps j ≤ E →
        ∀ p ∈ Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0,
          Cr⁻¹ * |p.1| ≤ re j p ∧ re j p ≤ Cr * |p.1| ∧
          |partialU (De j) (re j) p| ≤ Cru ∧
          |bondiGammabar (De j) (re j) p| ≤ Cg ∧
          |partialV (De j) (phie j) p| ≤ C1 *
            (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ (n - 1) * |p.1| ^ (-1 / 2 : ℝ)))
    (hRR654 : ∃ UG CG EG : ℝ, 0 < UG ∧ 0 < CG ∧ 0 < EG ∧
      ∀ j, |uIn j| ≤ UG → 0 < eps j → eps j < EG → eps j < Elem.eps1 (uIn j) → ContDiffOn ℝ 3 (phie j) (Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0) ∧
      ContDiffOn ℝ 3 (fun q => Real.log ((Omega2e j) q)) (Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0) ∧
      ContDiffOn ℝ 4 (re j) (Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0) ∧ ∀ p ∈ Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0,
      CG⁻¹ * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV (De j) (re j) p ∧
      partialV (De j) (re j) p ≤ CG * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
      CG⁻¹ * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ≤ bondiGamma (De j) (Omega2e j) (re j) p ∧
      bondiGamma (De j) (Omega2e j) (re j) p ≤ CG * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
      CG⁻¹ * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ≤ (Omega2e j) p ∧
      (Omega2e j) p ≤ CG * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ∧
      |partialV (De j) (phie j) p| ≤ CG * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ (n - 1) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV (De j) (fun q => Real.log ((Omega2e j) q)) p| ≤ CG * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV (De j) (partialV (De j) (re j)) p| ≤ CG * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 3) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |p.2| ^ (2 * (n : ℝ) - 2)) ∧
      |partialV (De j) (partialV (De j) (phie j)) p| ≤ CG * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |(inverseChart j) p.2| ^ (n - 2) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV (De j) (partialV (De j) (fun q => Real.log ((Omega2e j) q))) p| ≤ CG * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV (De j) (partialV (De j) (partialV (De j) (re j))) p| ≤ CG * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 4) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |(inverseChart j) p.2| ^ (2 * (n : ℝ) - 3)) ∧
      |partialV (De j) (partialV (De j) (partialV (De j) (phie j))) p| ≤ CG * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 3) + |(inverseChart j) p.2| ^ (n - 3) * |p.1| ^ (-1 / 2 : ℝ) + |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) * |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1)) ∧
      |partialU (De j) (phie j) p| ≤ CG * |p.1| ^ (-1 : ℝ)) ,
      ∃ U C E : ℝ, 0 < U ∧ 0 < C ∧ 0 < E ∧ ∀ j,
        |uIn j| ≤ U → eps j ≤ E →
        ∀ u ∈ Icc (uIn j) (Elem.uEps (eps j)),
          (∀ q : KFamily, |q.value (De j) (Omega2e j) (re j) (phie j) (u, 0)| ≤
            C * |u| ^ (-q.weight)) ∧
          |bondiGammabar (De j) (re j) (u, 0)| ≤ C := by
  intro inverseChart hS2C0 hRR654
  apply s2At0E_of_full_predecessors hn hAdmissible hu hw hsol hi hDomain ?_ hRR654
  obtain ⟨U,Cr,Cru,Cg,C1,E,hU,hCr,hCru,hCg,hC1,hE,hC0⟩ := hS2C0
  obtain ⟨UG,CG,EG,hUG,hCG,hEG,hG⟩ := hRR654
  refine ⟨min U UG,Cr,Cru,Cg,CG,C1,min E (EG/2),lt_min hU hUG,hCr,hCru,hCg,hCG,hC1,
    lt_min hE (half_pos hEG),?_⟩
  intro j huJ heJ p hp
  obtain ⟨hrlo,hrhi,hru,hgb,hg1⟩ :=
    hC0 j (huJ.trans (min_le_left _ _)) (heJ.trans (min_le_left _ _)) p hp
  have hEJ := (heJ.trans (min_le_right _ _)).trans_lt (half_lt_self hEG)
  have hGJ := hG j (huJ.trans (min_le_right _ _)) (hAdmissible j).1 hEJ (hAdmissible j).2
  obtain ⟨_,_,_,hRows⟩ := hGJ
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hS1⟩ := hRows p hp
  exact ⟨hrlo,hrhi,hru,hgb,hS1,hg1⟩

end CriticalCollapse.MiscBGB
