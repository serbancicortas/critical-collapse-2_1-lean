module

public import CriticalCollapse.Proofs.Gcc258.Geometry
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set Filter Topology LocRi191

/-- Graph node GT-CONT-C, bounds: on the compact
half-collar the source fields (r,log Omega²,phi) and all first chart partials
have a common finite C1 bound; away from tau=0 the radius has a positive
minimum. This applies to every development containing the whole collar. -/
theorem gtContC_bounds {k : ℕ} {Λ u₁ uS X₂ δ aN : ℝ} {a : ℝ → ℝ}
    {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (Geom.kM u₁ uS X₂) (Geom.dataM u₁ uS X₂)
      centerLine a Ωd rd φd)
    (hδ : 0 < δ) (haN : 0 < aN)
    (hcol : mixedCollar u₁ uS X₂ δ aN ⊆ d.domain) :
    ∃ CN > 0, ∃ rN > 0,
      (∀ p ∈ closure (mixedCollar u₁ uS X₂ (δ/2) (aN/2)),
        |d.radius p| + |Real.log (d.lapse p)| + |d.scalar p| +
        |partialU d.domain d.radius p| + |partialU d.domain (fun q => Real.log (d.lapse q)) p| +
        |partialU d.domain d.scalar p| + |partialV d.domain d.radius p| +
        |partialV d.domain (fun q => Real.log (d.lapse q)) p| + |partialV d.domain d.scalar p| ≤ CN) ∧
      (∀ p ∈ closure (mixedCollar u₁ uS X₂ (δ/2) (aN/2)),
        δ/4 ≤ p.2-p.1 → rN ≤ d.radius p) := by
  let C := closure (mixedCollar u₁ uS X₂ (δ/2) (aN/2))
  obtain ⟨hC,hsub⟩ := gtContC_halfClosure (u₁ := u₁) (uS := uS) (X₂ := X₂) hδ haN
  have hCD : C ⊆ d.domain := hsub.trans hcol
  have hs := d.solution
  have hk := hs.1
  have hr : ContDiffOn ℝ 2 d.radius d.domain := hs.2.2.2.1.of_le
    (by exact_mod_cast (by omega : 2 ≤ k+1))
  have hw : ContDiffOn ℝ 2 (fun p => Real.log (d.lapse p)) d.domain :=
    (hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).of_le (by exact_mod_cast hk)
  have hf : ContDiffOn ℝ 2 d.scalar d.domain := hs.2.2.2.2.1.of_le (by exact_mod_cast hk)
  have cru := (Calc.contDiffOn_partialU hs.2.1 hr).continuousOn
  have cwu := (Calc.contDiffOn_partialU hs.2.1 hw).continuousOn
  have cfu := (Calc.contDiffOn_partialU hs.2.1 hf).continuousOn
  have crv := (Calc.contDiffOn_partialV hs.2.1 hr).continuousOn
  have cwv := (Calc.contDiffOn_partialV hs.2.1 hw).continuousOn
  have cfv := (Calc.contDiffOn_partialV hs.2.1 hf).continuousOn
  obtain ⟨B,hB⟩ := hC.exists_bound_of_continuousOn
    ((hr.continuousOn.prodMk (hw.continuousOn.prodMk (hf.continuousOn.prodMk
      (cru.prodMk (cwu.prodMk (cfu.prodMk (crv.prodMk (cwv.prodMk cfv)))))))).mono hCD)
  have hnorm : ∀ p ∈ C,
      |d.radius p| + |Real.log (d.lapse p)| + |d.scalar p| +
      |partialU d.domain d.radius p| + |partialU d.domain (fun q => Real.log (d.lapse q)) p| +
      |partialU d.domain d.scalar p| + |partialV d.domain d.radius p| +
      |partialV d.domain (fun q => Real.log (d.lapse q)) p| + |partialV d.domain d.scalar p| ≤
        9*(|B|+1) := by
    intro p hp
    have HH := hB p hp
    simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at HH
    rcases HH with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
    linarith [le_abs_self B]
  let A := C ∩ {p : ℝ × ℝ | δ/4 ≤ p.2-p.1}
  have hA : IsCompact A := hC.inter_right (isClosed_le continuous_const (continuous_snd.sub continuous_fst))
  have hpos : ∀ p ∈ A, 0 < d.radius p := by
    intro p hp
    apply d.positive p (hCD hp.1)
    change p.1 ≠ p.2
    intro he
    have hh := hp.2
    change δ/4 ≤ p.2-p.1 at hh
    rw [he,sub_self] at hh
    linarith
  have hmin : ∃ rN > 0, ∀ p ∈ A, rN ≤ d.radius p := by
    by_cases hne : A.Nonempty
    · obtain ⟨p,hp,hpmin⟩ := hA.exists_isMinOn hne (hr.continuousOn.mono (fun _ hp => hCD hp.1))
      exact ⟨d.radius p,hpos p hp,fun q hq => hpmin hq⟩
    · exact ⟨1,zero_lt_one,fun p hp => False.elim (hne ⟨p,hp⟩)⟩
  obtain ⟨rN,hrN,H⟩ := hmin
  exact ⟨9*(|B|+1),by positivity,rN,hrN,hnorm,fun p hp hτ => H p ⟨hp,hτ⟩⟩

end CriticalCollapse.Gcc258
