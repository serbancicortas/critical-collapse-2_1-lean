module

public import CriticalCollapse.Proofs.SmallSet2.Loc4S
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.GGGou2.FormalRelations

@[expose] public section
namespace CriticalCollapse.C3xK
open Set Abel Loc4 Loc4b SideS SideS2 SideS3 SmallSet2 Loc4D3

/-- Graph node C3X-REP (C3-X L.274–275): commuting twice in time
and then taking either first derivative gives the two order-three formulas. -/
theorem c3xRep_sTime {t₀ δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (sideTriangle t₀ δ)) :
    let Δ := sideTriangle t₀ δ
    let gtt := partialV Δ (partialV Δ g)
    EqOn (partialV Δ (partialV Δ (partialV Δ (sideS g))))
      (partialV Δ (sideS gtt)) Δ ∧
    EqOn (partialU Δ (partialV Δ (partialV Δ (sideS g))))
      (partialU Δ (sideS gtt)) Δ := by
  have he := loc4S_tCommute_iterate hδ 2 0 hg
  simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using
    And.intro (partialV_congr he) (partialU_congr he)

/-- Graph node C3X-REP (C3-X L.275–277): the complete four S
representations at k=3, on the closed sideways triangle. The operators
`avgI 1` and `avgI 2` are precisely the source's weighted averages A₁,A₂. -/
theorem c3xRep_sThree {t₀ δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (sideTriangle t₀ δ)) :
    let Δ := sideTriangle t₀ δ
    let ψ := sideS g
    let gtt := partialV Δ (partialV Δ g)
    let T := fun p => partialV Δ g p + partialV Δ (sideS gtt) p
    let R := fun p => partialU Δ g p + partialU Δ (sideS gtt) p
    EqOn (partialV Δ (partialV Δ (partialV Δ ψ))) (partialV Δ (sideS gtt)) Δ ∧
    EqOn (partialU Δ (partialV Δ (partialV Δ ψ))) (partialU Δ (sideS gtt)) Δ ∧
    EqOn (partialU Δ (partialU Δ (partialV Δ ψ))) (fun p => T p - avgI 1 T p) Δ ∧
    EqOn (partialU Δ (partialU Δ (partialU Δ ψ))) (fun p => R p - avgI 2 R p) Δ := by
  dsimp only
  let Δ := sideTriangle t₀ δ
  let h := fun p => g p + partialV Δ (partialV Δ (sideS g)) p
  have hu := uniqueDiffOn_sideTriangle (t₀ := t₀) hδ
  have hψ : ContDiffOn ℝ 3 (sideS g) Δ := loc4S_regularity hδ (by norm_num) hg
  have hψtt : ContDiffOn ℝ 1 (partialV Δ (partialV Δ (sideS g))) Δ :=
    contDiffOn_dirD hu (contDiffOn_dirD hu hψ)
  have hgd : DifferentiableOn ℝ g Δ := hg.differentiableOn (by norm_num)
  have hhd : DifferentiableOn ℝ (partialV Δ (partialV Δ (sideS g))) Δ :=
    hψtt.differentiableOn (by norm_num)
  have ht := c3xRep_sTime hδ hg
  let T := fun p => partialV Δ g p + partialV Δ (sideS (partialV Δ (partialV Δ g))) p
  let R := fun p => partialU Δ g p + partialU Δ (sideS (partialV Δ (partialV Δ g))) p
  have hT : EqOn (partialV Δ h) T Δ := by
    intro p hp
    rw [show partialV Δ h p = partialV Δ g p +
      partialV Δ (partialV Δ (partialV Δ (sideS g))) p from
        DoubleNull.partialV_add (hu p hp) (hgd p hp) (hhd p hp)]
    rw [ht.1 hp]
  have hR : EqOn (partialU Δ h) R Δ := by
    intro p hp
    rw [show partialU Δ h p = partialU Δ g p +
      partialU Δ (partialV Δ (partialV Δ (sideS g))) p from
        DoubleNull.partialU_add (hu p hp) (hgd p hp) (hhd p hp)]
    rw [ht.2 hp]
  refine ⟨ht.1, ht.2, ?_, ?_⟩
  · have he := loc4S_RR hδ (m := 3) (by norm_num) hg 0 1 (by omega)
    intro p hp
    have he' : partialU Δ (partialU Δ (partialV Δ (sideS g))) p =
        partialV Δ h p - avgI 1 (partialV Δ h) p := he hp
    rw [he', hT hp, avgI_congr_on (rhoStar_deltaJ t₀ δ) 1 hT hp]
  · have he := loc4S_RR hδ (m := 3) (by norm_num) hg 1 0 (by omega)
    intro p hp
    have he' : partialU Δ (partialU Δ (partialU Δ (sideS g))) p =
        partialU Δ h p - avgI 2 (partialU Δ h) p := he hp
    rw [he', hR hp, avgI_congr_on (rhoStar_deltaJ t₀ δ) 2 hR hp]

/-- Graph node C3X-REP (C3-X L.282–283): all k=2 S formulas,
with C¹ data and within-domain second derivatives. -/
theorem c3xRep_sTwo {t₀ δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) :
    let Δ := sideTriangle t₀ δ
    let h := fun p => g p + partialV Δ (sideS (partialV Δ g)) p
    EqOn (partialV Δ (partialV Δ (sideS g)))
      (partialV Δ (sideS (partialV Δ g))) Δ ∧
    EqOn (partialU Δ (partialV Δ (sideS g)))
      (partialU Δ (sideS (partialV Δ g))) Δ ∧
    EqOn (partialU Δ (partialU Δ (sideS g))) (fun p => h p - avgI 1 h p) Δ := by
  dsimp only
  have he := gtCtS0_timeCommutation hδ hg
  have he2 := partialV_congr he
  refine ⟨he2, partialU_congr he, ?_⟩
  have hh : EqOn (fun p => g p + partialV (sideTriangle t₀ δ)
      (partialV (sideTriangle t₀ δ) (sideS g)) p)
    (fun p => g p + partialV (sideTriangle t₀ δ)
      (sideS (partialV (sideTriangle t₀ δ) g)) p) (sideTriangle t₀ δ) :=
    fun p hp => congrArg (g p + ·) (he2 hp)
  intro p hp
  rw [(loc4S_radialRecovery hδ hg).2 hp]
  dsimp only
  rw [he2 hp, avgI_congr_on (rhoStar_deltaJ t₀ δ) 1 hh hp]

/-- Graph node C3X-REP (C3-X L.274–283): every order-two or
order-three derivative word of S is its canonical radial/time derivative,
so the displayed representations cover every ordering of partials. -/
theorem c3xRep_sWords {t₀ δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 2 ≤ m)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ (m-1 : ℕ) g (sideTriangle t₀ δ))
    (w : List Bool) (hw : w.length ≤ m) :
    let Δ := sideTriangle t₀ δ
    EqOn (GGGou2.wordPartial Δ w (sideS g))
      ((partialU Δ)^[w.count true] ((partialV Δ)^[w.count false] (sideS g))) Δ :=
  GGGou2.wordPartial_eq_canonical (uniqueDiffOn_sideTriangle hδ)
    (subset_closure_interior_deltaJ t₀ hδ) w (loc4S_regularity hδ hm hg) hw

end CriticalCollapse.C3xK
