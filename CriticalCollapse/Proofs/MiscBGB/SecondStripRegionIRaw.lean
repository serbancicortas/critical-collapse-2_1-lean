module

public import CriticalCollapse.Proofs.MiscBGB.CommonRegionITransfer
public import CriticalCollapse.Proofs.GarfR.Bounds
public import CriticalCollapse.Proofs.MiscBGB.MonomialBounds

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Elem Ri211 GarfExact
open scoped ContDiff

/-- S2-K20 raw Region I jets (Prop. 3.1, arXiv v1 L.1207–1263): the actual
selected background has the radius and scalar second and third outgoing
bounds supplied by U9 and the explicit Garfinkle estimates. -/
theorem bgSource_regionI_high_outgoing {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hΛ ∧
    ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ U →
      let R := regionK (b0c n ^ 2)
        ((4 : ℝ) ^ (zC (b0c n) - 1) * |Λ| ^ (1 / b0c n ^ 2)) uIn
      let r := bgSourceRadius hn hΛ uIn
      let φ := bgSourceScalar hn hΛ uIn
      ∀ p ∈ R,
        |partialV R (partialV R r) p| ≤
          C * (r p * (|p.1| / |p.2|) ^ (b0c n ^ 2 + 1)) ∧
        |partialV R (partialV R (partialV R r)) p| ≤
          C * (|p.1| ^ (b0c n ^ 2 + 2) * |p.2| ^ (-b0c n ^ 2 - 2)) ∧
        |partialV R (partialV R φ) p| ≤
          C * (|p.1| ^ (-1 / 2 : ℝ) * |p.2| ^ (-3 / 2 : ℝ) +
            r p * |p.1| ^ (b0c n ^ 2) * |p.2| ^ (-b0c n ^ 2 - 1)) ∧
        |partialV R (partialV R (partialV R φ)) p| ≤
          C * (|p.1| ^ (-1 / 2 : ℝ) * |p.2| ^ (-5 / 2 : ℝ) +
            |p.1| ^ (b0c n ^ 2 + 1) * |p.2| ^ (-b0c n ^ 2 - 2)) := by
  obtain ⟨_,_,C,hC,U,hU,hU1,hUS,_,_,_,_,H⟩ := u9Bg hn hΛ
  refine ⟨C + 1,by linarith,U,hU,hU1,hUS,?_⟩
  intro uIn huIn hcut R r φ p hp
  obtain ⟨O',r',φ',HS,_,HID⟩ :=
    H 0 uIn (by norm_num) (by norm_num) huIn hcut (b0c n) (Or.inl rfl)
  obtain ⟨_,her,heφ,_⟩ := HID rfl
  have hs := HS.1
  have hrows := HS.2.2.2.2.2.2.2.2.1
  have hfirst := hrows.2.1
  have hsecond := hrows.2.2.1
  have hlapse := HS.2.2.2.2.2.2.2.2.2.1
  have hthird := HS.2.2.2.2.2.2.2.2.2.2
  have hR : UniqueDiffOn ℝ R := (hs 3 (by norm_num)).2.1
  have hsub : R ⊆ D0 := fun q hq => ⟨hq.2.2.1,
    (bgSource_regionI_subset hn hΛ uIn hq).2.2⟩
  have hφ' : ContDiffOn ℝ 3 φ' R := (hs 3 (by norm_num)).2.2.2.2.1
  have hg0 : ContDiffOn ℝ 3 (GarfExact.phi (b0c n)) D0 :=
    (garfExact_smooth (b0c n)).2.of_le (by norm_num)
  have hg := hg0.mono hsub
  have eV {f g : ℝ × ℝ → ℝ} (hfg : EqOn f g R) :
      EqOn (partialV R f) (partialV R g) R :=
    fun q hq => Calc.partialV_congr hfg hq
  have eG {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f D0) :
      EqOn (partialV R f) (partialV D0 f) R :=
    fun q hq => Model2.partialV_subset hsub hR hq
      (hf.differentiableOn (by norm_num) q (hsub hq))
  have hg1 := Calc.contDiffOn_partialV (n := 2) GarfExact.garfExact_uniqueDiff hg0
  have hg2 := Calc.contDiffOn_partialV (n := 1) GarfExact.garfExact_uniqueDiff hg1
  have eg1 := eG (hg0.of_le (by norm_num))
  have eg2 := (eV eg1).trans (eG (hg1.of_le (by norm_num)))
  have eg3 := (eV eg2).trans (eG hg2)
  let F : ℝ × ℝ → ℝ := fun q => φ' q - GarfExact.phi (b0c n) q
  have subV {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f R) (hgc : ContDiffOn ℝ 1 g R) :
      EqOn (partialV R (fun q => f q - g q))
        (fun q => partialV R f q - partialV R g q) R := by
    intro q hq
    exact DoubleNull.partialV_sub (hR q hq)
      (hf.differentiableOn (by norm_num) q hq) (hgc.differentiableOn (by norm_num) q hq)
  have hp1 := Calc.contDiffOn_partialV (n := 2) hR hφ'
  have hp2 := Calc.contDiffOn_partialV (n := 1) hR hp1
  have hgr1 := Calc.contDiffOn_partialV (n := 2) hR hg
  have hgr2 := Calc.contDiffOn_partialV (n := 1) hR hgr1
  have ef1 : EqOn (partialV R F)
      (fun q => partialV R φ' q - partialV R (GarfExact.phi (b0c n)) q) R :=
    subV (hφ'.of_le (by norm_num)) (hg.of_le (by norm_num))
  have ef2 := (eV ef1).trans (subV (hp1.of_le (by norm_num)) (hgr1.of_le (by norm_num)))
  have ef3 := (eV ef2).trans (subV hp2 hgr2)
  obtain ⟨ha0,ha1, _⟩ := strip_exponent_margins hn
  have hc : 3/4 ≤ b0c n ^ 2 ∧ b0c n ^ 2 < 1 := by
    rw [b0Par_c_sq n hn]
    have hnR : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact ⟨by linarith only [ha0],sub_lt_self _ (by positivity)⟩
  have hgar := GarfR.garfinkleApproximationProposition_boundsFromExplicitFormulas
    (b0c n) hc (hsub hp)
  have hr2 := (hfirst p hp).2.2.2.2
  have hr3 := (hlapse p hp).2.2.2.2.2.2.1
  have hφ2 := (hsecond p hp).2.2.1
  have hφ3 := hthird.1.2.1 p hp
  change |partialV R (partialV R F) p| ≤ _ at hφ2
  change |partialV R (partialV R (partialV R F)) p| ≤ _ at hφ3
  rw [ef2 hp] at hφ2
  rw [ef3 hp] at hφ3
  dsimp only at hφ2 hφ3
  rw [eg2 hp] at hφ2
  rw [eg3 hp] at hφ3
  have er2 := eV (eV her) hp
  have er3 := eV (eV (eV her)) hp
  have ep2 := eV (eV heφ) hp
  have ep3 := eV (eV (eV heφ)) hp
  have hr0 : 0 ≤ r' p := (by linarith only [hp.2.2.1] : 0 ≤ (p.2-p.1)/4).trans
    ((hrows.1 p hp).1.2.2.2.2.1)
  dsimp only [r, φ]
  rw [← her hp, ← er2, ← er3, ← ep2, ← ep3]
  refine ⟨?_,?_,?_,?_⟩
  · have hm := mul_le_mul_of_nonneg_right (show C ≤ C+1 by linarith)
      (show 0 ≤ r' p * (|p.1| / |p.2|) ^ (b0c n ^ 2 + 1) by positivity)
    exact hr2.trans (by simpa only [mul_assoc] using hm)
  · have hm := mul_le_mul_of_nonneg_right (show C ≤ C+1 by linarith)
      (show 0 ≤ |p.1| ^ (b0c n ^ 2 + 2) * |p.2| ^ (-b0c n ^ 2 - 2) by positivity)
    exact hr3.trans (by simpa only [mul_assoc] using hm)
  · have hh := abs_sub_le (partialV R (partialV R φ') p)
        (partialV D0 (partialV D0 (GarfExact.phi (b0c n))) p) 0
    simp only [sub_zero] at hh
    have hx : 0 ≤ |p.1| ^ (-1/2:ℝ) * |p.2| ^ (-3/2:ℝ) := by positivity
    have hy : 0 ≤ r' p * |p.1| ^ (b0c n ^ 2) * |p.2| ^ (-b0c n ^ 2 - 1) := by positivity
    nlinarith only [hh,hφ2,hgar.2.2.2.1,mul_nonneg hC.le hx,hy]
  · have hh := abs_sub_le (partialV R (partialV R (partialV R φ')) p)
        (partialV D0 (partialV D0 (partialV D0 (GarfExact.phi (b0c n)))) p) 0
    simp only [sub_zero] at hh
    have hx : 0 ≤ |p.1| ^ (-1/2:ℝ) * |p.2| ^ (-5/2:ℝ) := by positivity
    have hy : 0 ≤ |p.1| ^ (b0c n ^ 2 + 1) * |p.2| ^ (-b0c n ^ 2 - 2) := by positivity
    nlinarith only [hh,hφ3,hgar.2.2.2.2.2.1,mul_nonneg hC.le hx,hy]

end CriticalCollapse.MiscBGB
