module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.PrescribedLowerDifferences
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.SmallPowerEdge
public import CriticalCollapse.Proofs.CondRIIE1_BD.Geometry
public import CriticalCollapse.Proofs.RrChainB.I2CoveredDevelopment

@[expose] public section
namespace CriticalCollapse.Cond

open Set B0 B0x287 BnChainA DoubleNull Elem EpsChainB Geom Gt36 LocRi191 MiscBGB NCData
  RiEps RrChainB RrChainC Rrx294

/-- Both derivative differences throughout the prescribed lower strip. The
background derivatives are taken on the full standing cone in its V chart. -/
theorem exteriorFirstStrip_sharpSeam {n : ℕ} {Λ η : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hη : 0 < η) :
    let c := b0c n
    ∃ U > 0, ∃ e > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ob rb fb,
    IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ob rb fb →
    HasCenterData (b0D uIn) (phiCenterLog c) (paperLapse n Ob) (rb ∘ toUV n) (fb ∘ toUV n) →
    ∀ ε ∈ Ioo 0 (min e (eps1 uIn)),
      let t := uEps ε
      let s := epsilonSeam c Λ ε
      let Q := kM uIn t s
      let DB := b0P n uIn V₀
      ∀ Oe re fe, IsDoubleNullSolution 3 Λ Q Oe re fe →
      HasCenterData Q (phiCenterLog (cEps c ε)) Oe re fe →
      (∀ z ∈ Icc t s, re (t,z) = rb (toUV n (t,z)) ∧ fe (t,z) = (1-ε)*fb (toUV n (t,z))) →
      (∀ z ∈ Icc t s, 0 < partialV Q re (t,z)) →
      ∀ p ∈ firstStrip c Λ uIn ε,
      |bondiGammabar Q re p - bondiGammabar DB rb (toUV n p)| ≤ C*ε*|p.1|^(2-η) ∧
      |partialU Q fe p - (1-ε)*partialU DB fb (toUV n p)| ≤ C*ε*|p.1|^(1-alphaC c-η) := by
  intro c
  obtain ⟨η₀,hη₀,_,sharp⟩ := exteriorFirstStrip_prescribedLowerDifferences n hn Λ hΛ
  let δ := min η η₀
  let θ := δ/(40*(n:ℝ))
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hδ := lt_min hη hη₀
  have hθ : 0 < θ := div_pos hδ (by positivity)
  have hθδ : 2*θ ≤ δ := by
    dsimp only [θ]; rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hnR] : (2:ℝ) ≤ 40*n) hδ.le |> fun h => by linarith only [h]
  have hθη : 2*θ ≤ η := hθδ.trans (min_le_left _ _)
  obtain ⟨B,hB,Us,hUs,es,hes,H⟩ := sharp δ ⟨hδ,min_le_right _ _⟩
  obtain ⟨_,_,_,_,Ug,hUg,_,geom⟩ := BondiDifference.strip_geometry n hn Λ hΛ
  obtain ⟨Uo,hUo,order⟩ := epsilonRegion_uniform_order hn hΛ
  let U := min Us (min Ug Uo)
  let e := min es (1/16)
  let C := 2*(B*θ⁻¹)+B*θ⁻¹^2
  refine ⟨U,lt_min hUs (lt_min hUg hUo.1),e,lt_min hes (by norm_num),C,by dsimp [C]; positivity,?_⟩
  intro uIn hu V₀ hV Ob rb fb hs hc ε he t s Q DB Oe re fe sol cent tr slope
  have cone {Z : ℝ} (hz : U ≤ Z) : uIn ∈ Ico (-Z) 0 := ⟨(neg_le_neg hz).trans hu.1,hu.2⟩
  have cut {Z : ℝ} (hz : e ≤ Z) : ε ∈ Ioo 0 (min Z (eps1 uIn)) := ⟨he.1,he.2.trans_le (min_le_min_right _ hz)⟩
  have e16 := cut (min_le_right es (1/16))
  obtain ⟨hut,wide,_⟩ := order c (b0c_sq_eq n hn) uIn (cone (by simp [U,min_le_iff])) ε e16
  have ht := uEps_neg he.1
  have hd : cEps c ε ≠ 0 := mul_ne_zero (by linarith only [e16.2.trans_le (min_le_left _ _)]) (b0Par_c_pos n hn).ne'
  have sn : s < 0 := vCurveEps_neg c Λ ε t hΛ hd ht
  have hts : t < s := wide t ⟨hut.le,le_rfl⟩
  let I := regionIEps uIn t c Λ ε
  let S := firstStrip c Λ uIn ε
  let T := firstStripV n c Λ uIn ε
  have dom : I ∪ S = Q := by
    ext p
    constructor
    · rintro (hp | hp)
      · exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans (epsilon_curve_monotone hΛ hd (hp.2.1.trans_lt ht) ht hp.2.1)⟩
      · exact ⟨hp.1.1,hp.1.2.1,(wide p.1 ⟨hp.1.1,hp.1.2.1⟩).le.trans hp.1.2.2.1,hp.2⟩
    · intro hp
      rcases le_total p.2 (vCurveEps c Λ ε p.1) with h|h
      · exact Or.inl ⟨hp.1,hp.2.1,hp.2.2.1,h⟩
      · exact Or.inr ⟨⟨hp.1,hp.2.1,h,hp.2.2.2.trans sn.le⟩,hp.2.2.2⟩
  have iQ : I ⊆ Q := dom ▸ subset_union_left
  have sQ : S ⊆ Q := dom ▸ subset_union_right
  have ci := hasCenterData_restrict (gtContU_solution_two sol) cent iQ
    (rr63Dc2I2_regionUniqueDiff hut ht hΛ hd hts)
  have pos (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < partialV Q re p := by
    let b := min p.2 t
    have hb : p.1 ≤ b := le_min hp.2.2.1 hp.2.1
    have seg z (hz : z ∈ Icc p.1 b) : (z,p.2) ∈ Q :=
      ⟨hp.1.trans hz.1,hz.2.trans (min_le_right _ _),hz.2.trans (min_le_left _ _),hp.2.2.2⟩
    have edge : 0 < partialV Q re (b,p.2) := by
      rcases le_total p.2 t with h|h
      · rw [(cent.2 _ (seg b ⟨hb,le_rfl⟩) (min_eq_left h)).1]; norm_num
      · rw [show b = t from min_eq_right h]; exact slope _ ⟨h,hp.2.2.2⟩
    exact edge.trans_le (rrF1D_outgoingTransport sol hΛ.le hb seg (fun z hz => (cent.1 _ (seg z hz)).1))
  have rows := (H uIn (cone (min_le_left _ _)) V₀ hV Ob rb fb hs hc ε (cut (min_le_left _ _))
    Oe re fe (fun p hp => by
      have h : p ∈ Q := dom ▸ hp
      exact ⟨h.1,h.2.2.1,h.2.2.2.trans_lt sn⟩)
    (dom.symm ▸ sol) (dom.symm ▸ cent) ci (fun z hz => tr z hz.2.2)
    (fun p hp => dom.symm ▸ pos p (sQ hp)))
  obtain ⟨hSD,_,_,ut,invMap,neg,point⟩ := geom uIn (cone (by simp [U,min_le_iff])) ε e16
  have sub : T ⊆ DB := by
    rintro _ ⟨p,hp,rfl⟩
    have z := hSD hp
    have un := z.2.1.trans_lt z.2.2
    exact ⟨z.1,un,(b0Vchart_le_iff (by omega : 1 ≤ n) un z.2.2).mpr z.2.1,(b0Vchart_neg z.2.2).le.trans hV.le⟩
  intro p hp
  obtain ⟨_,hz,hinv,hx,hx1,_⟩ := point p hp
  let z := toUV n p
  let inv := fun l : ℝ × ℝ => (l.1,b0vOfV n l.2)
  have read {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f Q) : partialU T (f ∘ inv) z = partialU Q f p := by
    have H' := partialU_outgoing_pullback (I := Iio (0:ℝ)) (ut z hz) (fun l hl => neg l hl)
      (invMap.mono_right sQ) ((background_power_chart 2 hn).symm.hasDerivWithinAt (by decide) (neg z hz))
      (hf _ (sQ (invMap hz)))
    exact H'.trans (congrArg (partialU Q f) hinv)
  have back {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f DB) := Model2.partialU_subset sub ut hz (hf _ (sub hz))
  obtain ⟨hr,hf⟩ := rows z hz
  change |partialU T (re ∘ inv) z - partialU T rb z| ≤ B*θ⁻¹*ε*|p.1|^(2-θ) at hr
  change |partialU T (fe ∘ inv) z - partialU T (fun l => (1-ε)*fb l) z| ≤ B*θ⁻¹^2*ε*|p.1|^((c^2-1)/2-2*θ) at hf
  have dr := sol.2.2.2.1.differentiableOn (by decide)
  have df := sol.2.2.2.2.1.differentiableOn (by decide)
  have br := hs.2.2.2.1.differentiableOn (by decide)
  have bf := hs.2.2.2.2.1.differentiableOn (by decide)
  rw [read dr,back br] at hr
  rw [read df,back (bf.const_mul (1-ε)),GT03.partialU_const_mul _ (hs.2.1 _ (sub hz)) (bf _ (sub hz))] at hf
  have θp := Real.rpow_le_rpow_of_exponent_ge hx hx1 (show 2-η ≤ 2-θ by linarith)
  have αp := Real.rpow_le_rpow_of_exponent_ge hx hx1 (show 1-alphaC c-η ≤ (c^2-1)/2-2*θ by
    dsimp only [alphaC]; nlinarith only [(b0Par_c_sq_mem n hn).1.1,sq_nonneg (c^2-7/8),hθη])
  constructor
  · rw [bondiGammabar,bondiGammabar,← mul_sub,abs_mul,abs_neg,abs_of_pos two_pos]
    calc
      _ ≤ 2*(B*θ⁻¹*ε*|p.1|^(2-θ)) := mul_le_mul_of_nonneg_left hr (by norm_num)
      _ ≤ C*ε*|p.1|^(2-η) := by
        have ce : 0 ≤ ε := he.1.le
        have cf : 2*(B*θ⁻¹) ≤ C := le_add_of_nonneg_right (by positivity)
        simpa only [mul_assoc] using mul_le_mul (mul_le_mul_of_nonneg_right cf ce) θp
          (Real.rpow_nonneg (abs_nonneg p.1) _) (mul_nonneg (by dsimp [C]; positivity) ce)
  · have cf : B*θ⁻¹^2 ≤ C := le_add_of_nonneg_left (by positivity)
    exact hf.trans (mul_le_mul (mul_le_mul_of_nonneg_right cf he.1.le) αp
      (Real.rpow_nonneg (abs_nonneg p.1) _) (mul_nonneg (by dsimp [C]; positivity) he.1.le))

end CriticalCollapse.Cond
