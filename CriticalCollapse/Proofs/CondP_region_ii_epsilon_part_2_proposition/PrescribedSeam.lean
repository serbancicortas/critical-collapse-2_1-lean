module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.PairedFirstStrip
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.SharpDifferences
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.LowerGeometry
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.PhysicalMatchingJets
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.NativeSeamComparisons
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.BackgroundRadial

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 BdFam Elem Geom Gt36 NCData O2Chain RiEps Rrx294

/-- The prescribed lower polygon supplies the eight radial comparisons and
the two incoming comparisons at every time on the fixed seam (L.2732). -/
theorem regionIIEpsilonPart2_prescribedSeam {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    let c := b0c n
    ∃ η₀ > 0, ∀ η ∈ Ioc (0:ℝ) η₀, ∃ M > 0, ∃ U > 0, ∃ e > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ob rb fb,
      let P := b0P n uIn V₀
      let Db := b0D uIn
      let O := paperLapse n Ob
      let r := rb ∘ toUV n
      let f := fb ∘ toUV n
      IsDoubleNullSolution 3 Λ P Ob rb fb → HasCenterData Db (phiCenterLog c) O r f →
      ∀ ε ∈ Ioo 0 (min e (eps1 uIn)),
        let t := uEps ε
        let v := epsilonSeam c Λ ε
        let V := b0Vchart n v
        let D := kM uIn t v
        ∀ Oe re fe, IsDoubleNullSolution 3 Λ D Oe re fe →
        HasCenterData D (phiCenterLog (cEps c ε)) Oe re fe →
        (∀ z ∈ Icc t v, re (t,z) = r (t,z) ∧ fe (t,z) = (1-ε)*f (t,z)) →
        (∀ p ∈ D, 0 < partialV D re p) →
        ∀ u ∈ Icc uIn t,
          (∀ q : KFamily,
            |q.value D Oe re fe (u,v) - q.scale ε*q.value Db O r f (u,v)| ≤
              M*(ε*|u|^(-q.weight-η) + ε*|V| * |u|^(-10:ℝ))) ∧
          |bondiGammabar D re (u,v) - bondiGammabar Db r (u,v)| ≤ M*ε*|u|^(2-η) ∧
          |partialU D fe (u,v) - (1-ε)*partialU Db f (u,v)| ≤ M*ε*|u|^(1-alphaC c-η) := by
  intro c
  obtain ⟨ηA,hηA,_,sharp⟩ := regionIIEpsilonPart2_prescribedSharpDifferences n hn Λ hΛ
  obtain ⟨ηB,hηB,_,bondi⟩ := Part2Transport.firstStripBondiOfMatching n hn Λ hΛ
  let η₀ := min ηA (min ηB 1)
  refine ⟨η₀,lt_min hηA (lt_min hηB one_pos),?_⟩
  intro η hη
  have eta {z : ℝ} (hz : η₀ ≤ z) : η ∈ Ioc 0 z := ⟨hη.1,hη.2.trans hz⟩
  obtain ⟨C₀,hC₀,F,hF,UF,hUF,eF,heF,sharpRun⟩ := sharp η (eta (min_le_left _ _))
  obtain ⟨BR,hBR,UR,hUR,eR,heR,matching⟩ :=
    Part2Matching.prescribedMatchingJets hn hΛ (eta (by simp [η₀,min_le_iff]))
  obtain ⟨UG,hUG,hUG1,geometry⟩ := regionIIEpsilonPart2_lowerGeometry hn hΛ
  obtain ⟨UL,hUL,eL,heL,_,A,hA,leading⟩ := regionIIEpsilonPart2_lowerStripLeading hn hΛ
  let K := max 4 (2*(A+1))
  have h4 : 4 ≤ K := le_max_left _ _
  have hK : 0 < K := (by norm_num : (0:ℝ) < 4).trans_le h4
  obtain ⟨L,hL,UC,hUC,eC,heC,coeffs⟩ := firstStrip_bondiCoefficients_of_weakLogs hn hΛ hK (mul_pos two_pos hC₀)
  let B := max L F
  have hLB : L ≤ B := le_max_left _ _
  have hFB : F ≤ B := le_max_right _ _
  obtain ⟨M,hM,UB,hUB,eB,heB,_,convert⟩ :=
    bondi η (eta (by simp [η₀,min_le_iff])) B (hL.trans_le hLB) BR hBR
  let U := min (1/(4*A)) (min UG (min UL (min UF (min UR (min UC UB)))))
  let e := min (1/16) (min eL (min eF (min eR (min eC eB))))
  refine ⟨M,hM,U,lt_min (by positivity) (lt_min hUG (lt_min hUL (lt_min hUF (lt_min hUR (lt_min hUC hUB))))),
    e,lt_min (by norm_num) (lt_min heL (lt_min heF (lt_min heR (lt_min heC heB)))),?_⟩
  intro uIn hu V₀ hV Ob rb fb P Db O r f hs hc ε he t v V D Oe re fe hse hce htr hp
  have cone {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 := ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have cut {Z : ℝ} (h : e ≤ Z) : ε ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ h)⟩
  have h16 := cut (min_le_left _ _)
  let I := regionIEps uIn t c Λ ε
  let S := RrChainC.firstStrip c Λ uIn ε
  obtain ⟨hut,htv,hv,hdom,hsub,huni,hcurve⟩ :=
    geometry uIn (cone (by simp [U,min_le_iff])) ε h16
  change I ∪ S = D at hdom
  have hID : I ⊆ D := hdom ▸ (subset_union_left : I ⊆ I ∪ S)
  have hSD : S ⊆ D := hdom ▸ (subset_union_right : S ⊆ I ∪ S)
  have trace z (hz : (t,z) ∈ I) := htr z hz.2.2
  have htpos z (hz : z ∈ Icc t v) := hp (t,z) ⟨hut.le,le_rfl,hz⟩
  have hci := LocRi191.hasCenterData_restrict (LocRi191.gtContU_solution_two hse) hce hID huni
  have h1 := sharpRun uIn (cone (by simp [U,min_le_iff])) V₀ hV Ob rb fb hs hc ε (cut (by simp [e,min_le_iff]))
    Oe re fe hut (hdom.symm ▸ hsub) (hdom.symm ▸ hse) (hdom.symm ▸ hce) hci trace
    (fun p hp' => hdom.symm ▸ hp p (hSD hp'))
  rw [hdom] at h1
  have jets := matching uIn (cone (by simp [U,min_le_iff])) O r f
    (B0ChainB.paperChart_solutionAndPartialV hn hu.2 hV hs).1 hc ε (cut (by simp [e,min_le_iff]))
    D Oe re fe hID hse hce trace hp
  have lead := leading uIn (cone (by simp [U,min_le_iff])) V₀ hV Ob rb fb hs hc ε
    (cut (by simp [e,min_le_iff])) hut htv Oe re fe hse hce htpos htr
  have sizes := coeffs uIn (cone (by simp [U,min_le_iff])) V₀ hV Ob rb fb hs hc ε
    ⟨he.1,he.2.trans_le ((min_le_left _ _).trans (by simp [e,min_le_iff]))⟩ D Oe re
  have hd : cEps c ε ≠ 0 := mul_ne_zero (by linarith only [h16.2.trans_le (min_le_left _ _)]) (b0Par_c_pos n hn).ne'
  apply regionIIEpsilonPart2_nativeSeamComparisons hΛ hd he.1
  apply convert uIn (cone (by simp [U,min_le_iff])) V₀ hV Ob rb fb hs hc ε
    (cut (by simp [e,min_le_iff])) D Oe re fe hSD hse
  · intro p h
    obtain ⟨hr,hru,_⟩ := lead p h
    have hx0 := h.1.2.1.trans_lt (uEps_neg he.1)
    have hx : 0 < |p.1| := abs_pos.mpr hx0.ne
    have hxU : |p.1| ≤ U := by rw [abs_of_neg hx0]; linarith only [hu.1,h.1.1]
    have hx1 := hxU.trans ((show U ≤ UG by simp [U,min_le_iff]).trans hUG1)
    obtain ⟨lo,hi,bar⟩ := regionIIEpsilonPart2_lowerRadiusSize hx hx1 hA
      (hxU.trans (min_le_left _ _)) (sq_nonneg _) hr hru
    obtain ⟨a,b,c',d,e',f',g,i,j,k,l,m,o,q,z,w⟩ := sizes p h
      ((mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) h4) hx.le).trans lo)
      (hi.trans (le_mul_of_one_le_left hx.le (by linarith only [h4])))
      (hp p (hSD h)) (bar.trans (le_max_right _ _)) (h1.1 p h).1 (h1.1 p h).2
    have grow {y w : ℝ} (h : |y| ≤ L*w) := h.trans
      (mul_le_mul_of_nonneg_right hLB (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h) hL))
    refine ⟨(div_le_div_of_nonneg_left hx.le hL hLB).trans a,b.trans (by gcongr),
      (div_le_div_of_nonneg_left hx.le hL hLB).trans c',d.trans (by gcongr),e',f',
      (div_le_div_of_nonneg_left (by positivity) hL hLB).trans g,i,j.trans (by gcongr),
      k.trans hLB,l.trans hLB,grow m,grow o,grow q,?_,?_⟩
    · simpa only [mul_assoc] using grow (by simpa only [mul_assoc] using z)
    · simpa only [mul_assoc] using grow (by simpa only [mul_assoc] using w)
  · intro z hz
    obtain ⟨a,b,c',d,f'⟩ := h1.2 z hz
    have grow {y w : ℝ} (h : |y| ≤ F*w) := h.trans
      (mul_le_mul_of_nonneg_right hFB (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h) hF))
    simp only [mul_assoc] at a b c' d f' ⊢
    exact ⟨grow a,grow b,grow c',grow d,grow f'⟩
  · exact fun u hu' => jets _ (hcurve u hu')

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_prescribedSeam
