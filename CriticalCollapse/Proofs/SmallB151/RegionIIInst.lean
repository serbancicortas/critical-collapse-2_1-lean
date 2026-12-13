module

public import CriticalCollapse.Proofs.SmallB151.RegionIIGeom

@[expose] public section

namespace CriticalCollapse.SmallB151

open Set

/-- Instantiation lemma for `ℛ^II_{u,V}` ( Q5): for `p = (u,V) ∈ ℛ^II` with
`V_𝒞(u) < V` (non-degenerate), the carrier `regionIIRect n c Λ u_in u V` has unique derivatives,
lies in the closure of its interior, lies in `{u' < 0}`, and contains both families of
iterated-integration segments (arXiv v1 L.1553-1555). -/
theorem regionIIRect_geometry {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) {Λ : ℝ} (hΛ : Λ < 0) {uIn u V : ℝ}
    (hp : ((u, V) : ℝ × ℝ) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V) :
    UniqueDiffOn ℝ (regionIIRect n c Λ uIn u V) ∧
    regionIIRect n c Λ uIn u V ⊆ closure (interior (regionIIRect n c Λ uIn u V)) ∧
    (∀ q ∈ regionIIRect n c Λ uIn u V, q.1 < 0) ∧
    (∀ V' ∈ uIcc (coordV n (vCurve c Λ u)) V,
      ∀ u' ∈ uIcc u (uCurve c Λ (-|V'| ^ (2 * n))),
        (u', V') ∈ regionIIRect n c Λ uIn u V) ∧
    (∀ u' ∈ uIcc u (uCurve c Λ (-|V| ^ (2 * n))),
      ∀ V' ∈ uIcc (coordV n (vCurve c Λ u')) V, (u', V') ∈ regionIIRect n c Λ uIn u V) := by
  have hn1 : 1 ≤ n := by omega
  have hc : c ^ 2 ≠ 0 := by
    rw [hcn]
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    apply div_ne_zero <;> linarith
  have hΛ0 : Λ ≠ 0 := hΛ.ne
  obtain ⟨hu0, hu1, -, hV⟩ := (regionIIV_iff hn1 c Λ uIn (u, V)).1 hp
  obtain ⟨K, hK, hKeq⟩ := VC_eq_neg n hn1 c hcn Λ hΛ
  have hγ := two_sub_alphaC_mem n hn c hcn
  have hVC : (fun x => coordV n (vCurve c Λ x)) = fun x => -(K * |x| ^ (2 - alphaC c)) :=
    funext hKeq
  set VC : ℝ → ℝ := fun x => coordV n (vCurve c Λ x) with hVCdef
  have hcont : Continuous VC := by rw [hVC]; exact continuous_negPow hγ.1.le
  have hsm : StrictMonoOn VC (Iic 0) := by rw [hVC]; exact strictMonoOn_negPow hK hγ.1
  have hcv : ConvexOn ℝ (Iic 0) VC := by
    rw [hVC]; exact convexOn_negPow hK hγ.1 hγ.2.le
  -- the curve u_𝒞
  set uC : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n)) with huCdef
  have huCnonpos : ∀ W, uC W ≤ 0 := fun W => uCurve_nonpos _ _ _
  have huCneg : ∀ W, W < 0 → uC W < 0 := fun W hW =>
    uCurve_neg hΛ0 (neg_neg_of_pos (pow_pos (abs_pos.mpr hW.ne) _)).ne
  have hVCuC : ∀ W, W ≤ 0 → VC (uC W) = W := fun W hW => VC_uC n hn1 hc hΛ0 hW
  have hle : ∀ x y, x ≤ 0 → y ≤ 0 → (VC x ≤ VC y ↔ x ≤ y) := fun x y hx hy =>
    hsm.le_iff_le hx hy
  have hlt : ∀ x y, x ≤ 0 → y ≤ 0 → (VC x < VC y ↔ x < y) := fun x y hx hy =>
    hsm.lt_iff_lt hx hy
  have huCmono : ∀ V1 V2, V1 ≤ V2 → V2 ≤ 0 → uC V1 ≤ uC V2 := by
    intro V1 V2 h12 h2
    rw [← hle _ _ (huCnonpos _) (huCnonpos _), hVCuC _ (h12.trans h2), hVCuC _ h2]
    exact h12
  set b := uC V with hb
  have hbneg : b < 0 := huCneg V hV
  have hab : u < b := by
    by_contra h
    push_neg at h
    have := (hle b u hbneg.le hu1.le).2 h
    rw [hVCuC V hV.le] at this
    exact absurd hnd (not_lt.mpr this)
  have hfm : VC ((u + b) / 2) < V := by
    have hm : (u + b) / 2 < b := by linarith
    have := (hlt ((u + b) / 2) b (by linarith) hbneg.le).2 hm
    rwa [hVCuC V hV.le] at this
  have hconv : ConvexOn ℝ (Icc u b) VC :=
    hcv.subset (fun x hx => (hx.2.trans hbneg.le : x ≤ 0)) (convex_Icc u b)
  have hD := regionIIRect_eq hn1 (u := u) (V := V) hΛ0 hp
  rw [hD]
  refine ⟨uniqueDiffOn_curviTriangle hcont hconv hab hfm,
    subset_closure_interior_curviTriangle hcont hconv hab hfm, ?_, ?_, ?_⟩
  · intro q hq
    exact lt_of_le_of_lt hq.2.1 hbneg
  · intro V' hV' u' hu'
    rw [uIcc_of_le hnd.le] at hV'
    have hV'0 : V' ≤ 0 := hV'.2.trans hV.le
    have hub : u ≤ uC V' := by
      have := (hle u (uC V') hu1.le (huCnonpos _)).1
        (by rw [hVCuC V' hV'0]; exact hV'.1)
      exact this
    rw [uIcc_of_le hub] at hu'
    have hu'0 : u' ≤ 0 := hu'.2.trans (huCnonpos _)
    refine ⟨hu'.1, hu'.2.trans (huCmono V' V hV'.2 hV.le), ?_, hV'.2⟩
    have := (hle u' (uC V') hu'0 (huCnonpos _)).2 hu'.2
    rw [hVCuC V' hV'0] at this
    exact this
  · intro u' hu' V' hV'
    rw [uIcc_of_le hab.le] at hu'
    have hu'0 : u' ≤ 0 := hu'.2.trans hbneg.le
    have hle' : VC u' ≤ V := by
      have := (hle u' b hu'0 hbneg.le).2 hu'.2
      rwa [hVCuC V hV.le] at this
    rw [uIcc_of_le hle'] at hV'
    exact ⟨hu'.1, hu'.2, hV'.1, hV'.2⟩

end CriticalCollapse.SmallB151
