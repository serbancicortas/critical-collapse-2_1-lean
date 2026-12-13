module

public import CriticalCollapse.Proofs.B0ChainA.Triangular
public import CriticalCollapse.Proofs.B0ChainA.JetRigidity

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set Filter Topology B0

/-- Graph node B0-JET#rigidity-induction:
finite induction for the actual source jet equations. At each order the
explicit transport formulas, rather than an assumed homogeneous difference
system, imply radius selection, then scalar selection, then lapse selection.
Order four requires only radius. The hypotheses are the expanded source
transport equations, common order-zero coefficients and the source decay.
The radius/scalar selection uses r*z^2, so no additional blueshift asymptotic
or terminal transverse data is assumed. -/
theorem jet_finiteRigidity {a Λ : ℝ} (J : Fin 2 → C0Jet) (R4 : Fin 2 → ℝ → ℝ)
    (hpos : ∀ u ∈ Ico a 0, 0 < (J 0).r u)
    (hdr : ∀ u ∈ Ico a 0,
      HasDerivWithinAt (J 0).r ((J 0).rU u) (Ico a 0) u)
    (hbase : ∀ u ∈ Ico a 0,
      (J 1).r u = (J 0).r u ∧ (J 1).rU u = (J 0).rU u ∧
      (J 1).phiU u = (J 0).phiU u ∧ (J 1).Om u = (J 0).Om u)
    (hsource : ∀ s : Fin 2, ∀ u ∈ Ico a 0,
      (J s).rUV u = jetRhsR (J s) Λ 1 u ∧
      (J s).rUVV u = jetRhsR (J s) Λ 2 u ∧
      (J s).phiUV u = jetRhsP (J s) 1 u ∧
      (J s).phiUVV u = jetRhsP (J s) 2 u ∧
      (J s).OmV u = (J s).Om u * (J s).ellV u ∧
      (J s).OmVV u = (J s).Om u * ((J s).ellVV u + (J s).ellV u ^ 2) ∧
      (J s).OmVVV u = (J s).Om u * ((J s).ellVVV u +
        3 * (J s).ellVV u * (J s).ellV u + (J s).ellV u ^ 3))
    (htransportR : ∀ s : Fin 2, ∀ m : ℕ, 1 ≤ m → m ≤ 4 →
      ∀ u ∈ Ico a 0, HasDerivWithinAt (jetR (J s) (R4 s) m)
        (jetRhsR (J s) Λ m u) (Ico a 0) u)
    (htransportPL : ∀ s : Fin 2, ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
      ∀ u ∈ Ico a 0,
        HasDerivWithinAt (jetP (J s) m) (jetRhsP (J s) m u) (Ico a 0) u ∧
        HasDerivWithinAt (jetL (J s) m) (jetRhsL (J s) Λ m u) (Ico a 0) u)
    (hrlim : Tendsto (J 0).r (𝓝[<] 0) (𝓝 0))
    (hdecayR : ∀ s : Fin 2, ∀ m : ℕ, 1 ≤ m → m ≤ 4 →
      Tendsto (jetR (J s) (R4 s) m) (𝓝[<] 0) (𝓝 0))
    (hdecayPL : ∀ s : Fin 2, ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
      Tendsto (jetP (J s) m) (𝓝[<] 0) (𝓝 0) ∧
      Tendsto (jetL (J s) m) (𝓝[<] 0) (𝓝 0)) :
    ∀ m : ℕ, 1 ≤ m → m ≤ 4 → ∀ u ∈ Ico a 0,
      jetR (J 1) (R4 1) m u - jetR (J 0) (R4 0) m u = 0 ∧
      (m ≤ 3 →
        jetP (J 1) m u - jetP (J 0) m u = 0 ∧
        jetL (J 1) m u - jetL (J 0) m u = 0) := by
  have hn {u : ℝ} (hu : u ∈ Ioo a 0) : Ico a 0 ∈ 𝓝 u :=
    mem_of_superset (Ioo_mem_nhds hu.1 hu.2) Ioo_subset_Ico_self
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1 hm4
    have htri (u : ℝ) (hu : u ∈ Ico a 0) :
        jetRhsR (J 1) Λ m u - jetRhsR (J 0) Λ m u = 0 ∧
        (m ≤ 3 →
          (2 * (J 0).r u * (jetRhsP (J 1) m u - jetRhsP (J 0) m u) +
            (J 0).rU u * (jetP (J 1) m u - jetP (J 0) m u) +
            (J 0).phiU u * (jetR (J 1) (R4 1) m u -
              jetR (J 0) (R4 0) m u) = 0) ∧
          (jetRhsL (J 1) Λ m u - jetRhsL (J 0) Λ m u =
            -(J 0).phiU u * (jetP (J 1) m u - jetP (J 0) m u))) := by
      refine jet_rhs_triangular (hpos u hu).ne' (hbase u hu) ?_ hm1 hm4 ?_
      · intro K hK
        rcases (mem_insert_iff.mp hK) with hK | hK
        · rw [hK]; exact hsource 0 u hu
        · rw [mem_singleton_iff.mp hK]; exact hsource 1 u hu
      · intro i hi him
        have hh := ih i him hi (by omega) u hu
        exact ⟨sub_eq_zero.mp hh.1, fun hi3 =>
          ⟨sub_eq_zero.mp (hh.2 hi3).1, sub_eq_zero.mp (hh.2 hi3).2⟩⟩
    have hRc : ContinuousOn
        (fun u => jetR (J 1) (R4 1) m u - jetR (J 0) (R4 0) m u) (Ico a 0) :=
      fun u hu => ((htransportR 1 m hm1 hm4 u hu).sub
        (htransportR 0 m hm1 hm4 u hu)).continuousWithinAt
    have hdR : ∀ u ∈ Ioo a 0, HasDerivAt
        (fun u => jetR (J 1) (R4 1) m u - jetR (J 0) (R4 0) m u) 0 u := by
      intro u hu
      have hh := ((htransportR 1 m hm1 hm4 u ⟨hu.1.le,hu.2⟩).sub
        (htransportR 0 m hm1 hm4 u ⟨hu.1.le,hu.2⟩)).hasDerivAt (hn hu)
      rw [(htri u ⟨hu.1.le,hu.2⟩).1] at hh
      exact hh
    have hRlim : Tendsto
        (fun u => jetR (J 1) (R4 1) m u - jetR (J 0) (R4 0) m u) (𝓝[<] 0) (𝓝 0) := by
      simpa only [sub_self] using (hdecayR 1 m hm1 hm4).sub (hdecayR 0 m hm1 hm4)
    by_cases hm3 : m ≤ 3
    · have hPc : ContinuousOn (fun u => jetP (J 1) m u - jetP (J 0) m u) (Ico a 0) :=
        fun u hu => (((htransportPL 1 m hm1 hm3 u hu).1).sub
          ((htransportPL 0 m hm1 hm3 u hu).1)).continuousWithinAt
      have hLc : ContinuousOn (fun u => jetL (J 1) m u - jetL (J 0) m u) (Ico a 0) :=
        fun u hu => (((htransportPL 1 m hm1 hm3 u hu).2).sub
          ((htransportPL 0 m hm1 hm3 u hu).2)).continuousWithinAt
      have hdP : ∀ u ∈ Ioo a 0, HasDerivAt
          (fun u => jetP (J 1) m u - jetP (J 0) m u)
          (jetRhsP (J 1) m u - jetRhsP (J 0) m u) u := by
        intro u hu
        exact (((htransportPL 1 m hm1 hm3 u ⟨hu.1.le,hu.2⟩).1).sub
          ((htransportPL 0 m hm1 hm3 u ⟨hu.1.le,hu.2⟩).1)).hasDerivAt (hn hu)
      have hdL : ∀ u ∈ Ioo a 0, HasDerivAt
          (fun u => jetL (J 1) m u - jetL (J 0) m u)
          (jetRhsL (J 1) Λ m u - jetRhsL (J 0) Λ m u) u := by
        intro u hu
        exact (((htransportPL 1 m hm1 hm3 u ⟨hu.1.le,hu.2⟩).2).sub
          ((htransportPL 0 m hm1 hm3 u ⟨hu.1.le,hu.2⟩).2)).hasDerivAt (hn hu)
      have hPlim : Tendsto (fun u => jetP (J 1) m u - jetP (J 0) m u)
          (𝓝[<] 0) (𝓝 0) := by
        simpa only [sub_self] using
          ((hdecayPL 1 m hm1 hm3).1).sub ((hdecayPL 0 m hm1 hm3).1)
      have hLlim : Tendsto (fun u => jetL (J 1) m u - jetL (J 0) m u)
          (𝓝[<] 0) (𝓝 0) := by
        simpa only [sub_self] using
          ((hdecayPL 1 m hm1 hm3).2).sub ((hdecayPL 0 m hm1 hm3).2)
      obtain ⟨hR0,hP0,hL0⟩ := jet_triangularStep
        (fun u hu => (hdr u hu).continuousWithinAt) hRc hPc hLc hpos
        (fun u hu => (hdr u ⟨hu.1.le,hu.2⟩).hasDerivAt (hn hu)) hdR hdP hdL
        (fun u hu => ((htri u ⟨hu.1.le,hu.2⟩).2 hm3).1)
        (fun u hu => ((htri u ⟨hu.1.le,hu.2⟩).2 hm3).2)
        hrlim hRlim hPlim hLlim
      exact fun u hu => ⟨hR0 u hu, fun _ => ⟨hP0 u hu,hL0 u hu⟩⟩
    · have hR0 := jet_constantMode hRc hdR hRlim
      exact fun u hu => ⟨hR0 u hu, fun h => (hm3 h).elim⟩

end CriticalCollapse.B0ChainA
