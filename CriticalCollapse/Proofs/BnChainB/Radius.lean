module

public import CriticalCollapse.Proofs.Tr215.RadiusPositivity

@[expose] public section

namespace CriticalCollapse.BnChainB

open Set Geom

/-- Graph node BNCD-R, compact-boundary step (BNCD-CLOSE §3.2).
A positive continuous background cone derivative on the compact family
of moving cone segments has one positive lower bound. No continuity of
the perturbed solutions in the parameter is required. -/
theorem bncdR_boundary_minimum {J : Set ℝ} {u X : ℝ → ℝ}
    {g : ℝ → ℝ → ℝ}
    (hJ : IsCompact J)
    (hwidth : ∀ ε ∈ J, u ε < X ε)
    (hg : ContinuousOn (fun p : ℝ × ℝ =>
      g p.1 ((1-p.2)*u p.1+p.2*X p.1)) (J ×ˢ Icc (0 : ℝ) 1))
    (hpos : ∀ ε ∈ J, ∀ t ∈ Icc (u ε) (X ε), 0 < g ε t) :
    ∃ m > 0, ∀ ε ∈ J, ∀ t ∈ Icc (u ε) (X ε), m ≤ g ε t := by
  by_cases hne : J.Nonempty
  · have hK : IsCompact (J ×ˢ Icc (0 : ℝ) 1) := hJ.prod isCompact_Icc
    obtain ⟨p,hp,hmin⟩ := hK.exists_isMinOn
      (hne.prod ⟨0, by norm_num⟩) hg
    have hblend (ε s : ℝ) (hε : ε ∈ J) (hs : s ∈ Icc (0 : ℝ) 1) :
        (1-s)*u ε+s*X ε ∈ Icc (u ε) (X ε) := by
      constructor <;> nlinarith [hwidth ε hε, hs.1, hs.2]
    refine ⟨_, hpos p.1 hp.1 _ (hblend _ _ hp.1 hp.2), ?_⟩
    intro ε hε t ht
    let s := (t-u ε)/(X ε-u ε)
    have hden : 0 < X ε-u ε := sub_pos.mpr (hwidth ε hε)
    have hs : s ∈ Icc (0 : ℝ) 1 := by
      dsimp [s]
      exact ⟨div_nonneg (sub_nonneg.mpr ht.1) hden.le,
        (div_le_one hden).mpr (by linarith [ht.2])⟩
    have he : (1-s)*u ε+s*X ε = t := by
      dsimp [s]
      field_simp
      ring
    have hm := hmin (show (ε,s) ∈ J ×ˢ Icc (0 : ℝ) 1 from ⟨hε,hs⟩)
    change g p.1 ((1-p.2)*u p.1+p.2*X p.1) ≤ g ε ((1-s)*u ε+s*X ε) at hm
    rwa [he] at hm
  · refine ⟨1,by norm_num,?_⟩
    intro ε hε
    exact (hne ⟨ε,hε⟩).elim

/-- Graph node BNCD-R, propagation step (BNCD-CLOSE §3.2).
The landed BND-POSp theorem propagates a common positive cone derivative
through every closed backward polygon, and integration from the centre
gives the radius lower bound and its off-centre consequence. -/
theorem bncdR_propagation {J : Set ℝ} {Λ uIn : ℝ} {u X : ℝ → ℝ}
    {a : ℝ → ℝ → ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    {g : ℝ → ℝ → ℝ}
    (hΛ : Λ < 0) (hJ : IsCompact J)
    (hwidth : ∀ ε ∈ J, u ε < X ε)
    (hback : ∀ ε ∈ J, uIn < u ε)
    (hg : ContinuousOn (fun p : ℝ × ℝ =>
      g p.1 ((1-p.2)*u p.1+p.2*X p.1)) (J ×ˢ Icc (0 : ℝ) 1))
    (hpos : ∀ ε ∈ J, ∀ t ∈ Icc (u ε) (X ε), 0 < g ε t)
    (hsol : ∀ ε ∈ J,
      IsDoubleNullSolution 3 Λ (kM uIn (u ε) (X ε)) (Ω ε) (r ε) (φ ε))
    (hcentre : ∀ ε ∈ J, ∀ p ∈ kM uIn (u ε) (X ε), p.1 = p.2 →
      r ε p = 0 ∧ partialV (kM uIn (u ε) (X ε)) (r ε) p = 1/2 ∧
        Ω ε p = 1 ∧ φ ε p = a ε p.1)
    (hdata : ∀ ε ∈ J, ∀ t ∈ Icc (u ε) (X ε),
      derivWithin (fun s => r ε (u ε,s)) (Icc (u ε) (X ε)) t = g ε t) :
    ∃ m > 0, ∀ ε ∈ J, ∀ p ∈ kM uIn (u ε) (X ε),
      m ≤ partialV (kM uIn (u ε) (X ε)) (r ε) p ∧
      m*(p.2-p.1) ≤ r ε p ∧
      ∀ δ > 0, δ ≤ p.2-p.1 → m*δ ≤ r ε p := by
  obtain ⟨c,hc,hbound⟩ := bncdR_boundary_minimum hJ hwidth hg hpos
  refine ⟨min (1/2) c, lt_min (by norm_num) hc, ?_⟩
  intro ε hε p hp
  have h := Tr215.bndPosp hΛ (hback ε hε) (hwidth ε hε) hc
    (hsol ε hε) (hcentre ε hε) (fun t ht => by
      rw [hdata ε hε t ht]
      exact hbound ε hε t ht) p hp
  refine ⟨h.2,h.1,?_⟩
  intro δ _ hδ
  exact (mul_le_mul_of_nonneg_left hδ
    (le_min (by norm_num) hc.le)).trans h.1

end CriticalCollapse.BnChainB
