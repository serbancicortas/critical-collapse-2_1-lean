module

public import CriticalCollapse.Proofs.W3V3.Route
public import CriticalCollapse.Proofs.MiscSmall.Volterra

@[expose] public section
namespace CriticalCollapse.SmallA150
open Set Filter Topology MeasureTheory

/-- Within-domain `∂_v` at a point is the derivative of the `v`-slice within any
interval of the slice contained in the domain. -/
theorem partialV_slice {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {l h : ℝ}
    (hd : DifferentiableWithinAt ℝ f D p) (hsub : ∀ x ∈ Icc l h, (p.1, x) ∈ D) :
    HasDerivWithinAt (fun x => f (p.1, x)) (partialV D f p) (Icc l h) p.2 := by
  have hh := hd.hasFDerivWithinAt.comp_hasDerivWithinAt p.2
    ((hasDerivWithinAt_const p.2 (Icc l h) p.1).prodMk (hasDerivWithinAt_id p.2 (Icc l h))) hsub
  exact hh

/-- `∂_v` within the development equals `∂_v` within a closed box contained in it. -/
theorem partialV_eq_box {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {U l h : ℝ}
    (hlh : l < h) (hK : Icc 0 U ×ˢ Icc l h ⊆ D) (hp : p ∈ Icc 0 U ×ˢ Icc l h)
    (hdD : DifferentiableWithinAt ℝ f D p)
    (hdK : DifferentiableWithinAt ℝ f (Icc 0 U ×ˢ Icc l h) p) :
    partialV D f p = partialV (Icc 0 U ×ˢ Icc l h) f p := by
  have h1 := partialV_slice (l := l) (h := h) hdD (fun x hx => hK ⟨hp.1, hx⟩)
  have h2 := partialV_slice (l := l) (h := h) hdK (fun x hx => ⟨hp.1, hx⟩)
  exact (uniqueDiffOn_Icc hlh p.2 hp.2).eq_deriv _ h1 h2

/-- Differentiability within `D` at off-centre points of a function that is `C¹` on `D \ Γ`. -/
theorem diffWithin_of_offCentre {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffOn ℝ 1 f (D \ centerLine)) (hp : p ∈ D) (hpc : p ∉ centerLine) :
    DifferentiableWithinAt ℝ f D p := by
  apply (hf.differentiableOn (by norm_num) p ⟨hp, hpc⟩).mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin]
  exact ⟨centerLineᶜ, (isClosed_eq continuous_fst continuous_snd).isOpen_compl, hpc,
    fun q hq => ⟨hq.2, hq.1⟩⟩

/-- Fundamental theorem of calculus within a closed interval, for a continuous integrand. -/
theorem hasDerivWithinAt_primitive_Icc {g : ℝ → ℝ} {U u : ℝ}
    (hg : ContinuousOn g (Icc 0 U)) (hu : u ∈ Icc 0 U) :
    HasDerivWithinAt (fun s => ∫ x in (0:ℝ)..s, g x) (g u) (Icc 0 U) u := by
  have : Fact (u ∈ Icc 0 U) := ⟨hu⟩
  have hsub : uIcc 0 u ⊆ Icc 0 U := by
    rw [uIcc_of_le hu.1]; exact Icc_subset_Icc le_rfl hu.2
  exact intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 U) (t := Icc 0 U)
    ((hg.mono hsub).intervalIntegrable)
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u) (hg u hu)

/-- Graph node MG-W3V#dv3phi (Steps 3-4; via
`MG-W3V#dv3phi/route-difference-quotients`, formalised as `W3V3.mgW3vDv3phiRouteDifferenceQuotients`).
Let `(D,Ω²,r,φ)` be a `C^k` development (`k ≥ 2`, in particular a `C²` development) of
`φ_d ∈ C³([0,R])` and `K = [0,U] × [l,h] ⊆ D` an off-centre box (`U < l`, Step 0 box).
With `Z := ∂_v²φ`, `a := -∂_u r/(2r)`, `S` as in L1067, `N := ∂_u∂_vφ`:
`∂_v Z` exists on `K` (as the `v`-slice derivative within `[l,h]`) and equals a continuous
`W` (`= ∂_v³φ`); `∂_u Z = aZ + S = ∂_v N` (u-slice derivative within `[0,U]`); and the
transport (T3) `∂_u(∂_v³φ) = a ∂_v³φ + ∂_v a ∂_v²φ + ∂_v S` holds on `K`. -/
theorem mgW3vDv3phi {k : ℕ} {Λ R U l h : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    (hU : 0 < U) (hlh : l < h) (hUl : U < l) (hK : Icc 0 U ×ˢ Icc l h ⊆ D) :
    ∃ W : ℝ × ℝ → ℝ, ContinuousOn W (Icc 0 U ×ˢ Icc l h) ∧
      (∀ u ∈ Icc 0 U, ∀ v ∈ Icc l h,
        HasDerivWithinAt (fun x => partialV D (partialV D φ) (u, x)) (W (u, v)) (Icc l h) v) ∧
      (∀ u ∈ Icc 0 U, ∀ v ∈ Icc l h,
        HasDerivWithinAt (fun s => partialV D (partialV D φ) (s, v))
          (Ode.mgW3vA D r (u, v) * partialV D (partialV D φ) (u, v) + Ode.mgW3vS D r φ (u, v))
          (Icc 0 U) u ∧
        partialV D (partialU D (partialV D φ)) (u, v) =
          Ode.mgW3vA D r (u, v) * partialV D (partialV D φ) (u, v) + Ode.mgW3vS D r φ (u, v)) ∧
      (∀ u ∈ Icc 0 U, ∀ v ∈ Icc l h,
        HasDerivWithinAt (fun s => W (s, v))
          (Ode.mgW3vA D r (u, v) * W (u, v) +
            partialV D (Ode.mgW3vA D r) (u, v) * partialV D (partialV D φ) (u, v) +
            partialV D (Ode.mgW3vS D r φ) (u, v)) (Icc 0 U) u) := by
  have hR : 0 < R := hd.1
  have hOff : ∀ p ∈ Icc 0 U ×ˢ Icc l h, p ∉ centerLine := by
    intro p hp he
    change p.1 = p.2 at he
    linarith [hp.1.2, hp.2.1]
  have hNC := Ode.mgW3v_NC1 hd hK hOff
  have hNCD := Ode.mgW3v_NC1 hd (K := D \ centerLine) sdiff_subset (fun p hp => hp.2)
  have hsol := hd.2.2.2.2.2.1
  have hφ2 : ContDiffOn ℝ 2 φ D := hsol.2.2.2.2.1.of_le (by exact_mod_cast hsol.1)
  have hQ : ContDiffOn ℝ 1 (partialV D φ) D :=
    DoubleNull.contDiffOn_partialV hφ2 hsol.2.1
  have hZ : ContinuousOn (partialV D (partialV D φ)) (Icc 0 U ×ˢ Icc l h) :=
    (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hQ) hsol.2.1).continuousOn.mono hK
  have hh2R : h ≤ 2 * R := (hd.2.1 (hK (show (0, h) ∈ Icc 0 U ×ˢ Icc l h from
    ⟨⟨le_rfl, hU.le⟩, ⟨hlh.le, le_rfl⟩⟩))).2.2
  have hsubJ : Icc l h ⊆ Icc 0 (2 * R) := Icc_subset_Icc (by linarith) hh2R
  have hz0 := (MiscSmall.mgW3v_volterraInitial_regular hR hf).mono hsubJ
  let B : W3V3.VolterraBox U l h :=
    { u₁_positive := hU
      v_bounds := hlh
      z0 := MiscSmall.volterraInitial R φd
      a := Ode.mgW3vA D r
      S := Ode.mgW3vS D r φ
      Z := partialV D (partialV D φ)
      z0_reg := hz0
      a_reg := hNC.2.2.1
      S_reg := hNC.2.2.2.1
      Z_cont := hZ
      volterra := fun u hu v hv => MiscSmall.mgW3v_volterra hd hf hU.le hlh hUl hK hu hv }
  obtain ⟨W, hW, hWd, -, -, -, -, -, -, hZv⟩ := W3V3.mgW3vDv3phiRouteDifferenceQuotients B
  refine ⟨W, hW.1, hZv, ?_, ?_⟩
  · intro u hu v hv
    have hg : ContinuousOn (fun s => Ode.mgW3vA D r (s, v) * partialV D (partialV D φ) (s, v) +
        Ode.mgW3vS D r φ (s, v)) (Icc 0 U) :=
      ((W3V3.continuousOn_box_slice hNC.2.2.1.continuousOn hv).mul
        (W3V3.continuousOn_box_slice hZ hv)).add
        (W3V3.continuousOn_box_slice hNC.2.2.2.1.continuousOn hv)
    have hp := hasDerivWithinAt_primitive_Icc hg hu
    refine ⟨?_, hNC.2.2.2.2 (u, v) ⟨hu, hv⟩⟩
    have h2 := hp.const_add (MiscSmall.volterraInitial R φd v)
    refine h2.congr (fun s hs => ?_) ?_
    · exact B.volterra s hs v hv
    · exact B.volterra u hu v hv
  · intro u hu v hv
    have hp : (u, v) ∈ Icc 0 U ×ˢ Icc l h := ⟨hu, hv⟩
    have hda : partialV D (Ode.mgW3vA D r) (u, v) =
        partialV (Icc 0 U ×ˢ Icc l h) (Ode.mgW3vA D r) (u, v) :=
      partialV_eq_box hlh hK hp
        (diffWithin_of_offCentre (hNCD.2.2.1.of_le (by norm_num)) (hK hp) (hOff _ hp))
        (hNC.2.2.1.differentiableOn (by norm_num) _ hp)
    have hdS : partialV D (Ode.mgW3vS D r φ) (u, v) =
        partialV (Icc 0 U ×ˢ Icc l h) (Ode.mgW3vS D r φ) (u, v) :=
      partialV_eq_box hlh hK hp
        (diffWithin_of_offCentre hNCD.2.2.2.1 (hK hp) (hOff _ hp))
        (hNC.2.2.2.1.differentiableOn (by norm_num) _ hp)
    have := hWd u hu v hv
    rw [hda, hdS]
    convert this using 1
    simp only [W3V3.limitForcing, B]
    ring


/-- Graph node MG-W3V#dv3phi, Step 0 of: every off-centre point
`p = (u₁,v₁) ∈ D \ Γ` of a development lies in a closed box `K = [0,U] × [l,h] ⊆ D` with
`0 < U < l < h`, which is a neighbourhood of `p` within `D`. (`K ⊆ D` by relative
openness of `D` and the past-set property.) -/
theorem mgW3vStep0Box {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ R φd D Ω r φ) {p : ℝ × ℝ} (hp : p ∈ D) (hpc : p ∉ centerLine) :
    ∃ U l h : ℝ, 0 < U ∧ U < l ∧ l < h ∧ Icc 0 U ×ˢ Icc l h ⊆ D ∧
      p ∈ Icc 0 U ×ˢ Icc l h ∧ Icc 0 U ×ˢ Icc l h ∈ 𝓝[D] p := by
  have hdom : 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 2 * R := hd.2.1 hp
  have hne : p.1 ≠ p.2 := hpc
  have hlt : p.1 < p.2 := lt_of_le_of_ne hdom.2.1 hne
  obtain ⟨Uo, hUo, hDU⟩ := hd.2.2.1
  have hpU : p ∈ Uo := by rw [hDU] at hp; exact hp.1
  obtain ⟨ε0, hε0, hball⟩ := Metric.isOpen_iff.mp hUo p hpU
  set ε := min (ε0 / 2) ((p.2 - p.1) / 3) with hε
  have hεpos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ ε0 / 2 := min_le_left _ _
  have hε2 : ε ≤ (p.2 - p.1) / 3 := min_le_right _ _
  set c : ℝ × ℝ := (p.1 + ε, min (p.2 + ε) (2 * R)) with hc
  have hcdom : c ∈ domainOfDependence R := by
    change 0 ≤ p.1 + ε ∧ p.1 + ε ≤ min (p.2 + ε) (2 * R) ∧ min (p.2 + ε) (2 * R) ≤ 2 * R
    exact ⟨by linarith [hdom.1], le_min (by linarith) (by linarith), min_le_right _ _⟩
  have hcball : c ∈ Metric.ball p ε0 := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    apply max_lt
    · rw [show c.1 - p.1 = ε by simp only [hc]; ring, abs_of_pos hεpos]; linarith
    · have h1 : p.2 ≤ min (p.2 + ε) (2 * R) := le_min (by linarith) hdom.2.2
      have h2 : min (p.2 + ε) (2 * R) ≤ p.2 + ε := min_le_left _ _
      rw [abs_of_nonneg (by simp only [hc]; linarith)]
      simp only [hc]; linarith
  have hcD : c ∈ D := by rw [hDU]; exact ⟨hball hcball, hcdom⟩
  have hbox : Icc 0 (p.1 + ε) ×ˢ Icc (p.2 - ε) (min (p.2 + ε) (2 * R)) ⊆ D := by
    rintro ⟨s, v⟩ ⟨⟨hs0, hsU⟩, hvl, hvh⟩
    exact hd.2.2.2.1 c hcD (s, v)
      ⟨hs0, by linarith, hvh.trans (min_le_right _ _)⟩ hsU hvh
  refine ⟨p.1 + ε, p.2 - ε, min (p.2 + ε) (2 * R), by linarith [hdom.1], by linarith,
    lt_min (by linarith) (by linarith [hdom.2.2]), hbox, ⟨⟨hdom.1, by linarith⟩,
    ⟨by linarith, le_min (by linarith) hdom.2.2⟩⟩, ?_⟩
  rw [mem_nhdsWithin]
  refine ⟨{q : ℝ × ℝ | q.1 < p.1 + ε ∧ p.2 - ε < q.2 ∧ q.2 < p.2 + ε},
    (isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)), ⟨by linarith, by linarith, by linarith⟩, ?_⟩
  rintro q ⟨⟨h1, h2, h3⟩, hqD⟩
  have hqdom : 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 2 * R := hd.2.1 hqD
  exact ⟨⟨hqdom.1, h1.le⟩, h2.le, le_min h3.le hqdom.2.2⟩

end CriticalCollapse.SmallA150
