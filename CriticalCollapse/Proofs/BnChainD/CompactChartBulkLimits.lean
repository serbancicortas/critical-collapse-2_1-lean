module

public import CriticalCollapse.Proofs.BnChainD.CompactChartWindowLimits
public import CriticalCollapse.Proofs.BnChainD.CompactChartRadius
public import CriticalCollapse.Proofs.BnChainD.BulkSelectedAnalytic
public import CriticalCollapse.Proofs.BnChainD.SelectedBulkEquations
public import CriticalCollapse.Proofs.BnChainD.ExtendedBulkInitial
public import CriticalCollapse.Proofs.BnChainD.BulkCutoffBounds
public import CriticalCollapse.Proofs.BnChainC.CanonicalInteriorCompletion

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology B0 B0x287 B0ChainB Elem BnChainA BnChainB BnChainC Bnc181
  B03265 Gcc258 DoubleNull Geom GGGou2 NCData GtCt14 GtCore148

private theorem ambient_piece_bounds
    {n : ℕ} (hn : 4 ≤ n) {Λ a vStar δ : ℝ}
    {J : Set ℝ} {X : ℝ → ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hvStar : vStar < 0) (hJ : J ⊆ Ioo 0 1)
    (hδ : 0 < δ) (ha : ∀ ε ∈ J, a < uEps ε) (hX : ∀ ε ∈ J, uEps ε+δ ≤ X ε) :
    let D := fun ε => bnc04Domain a (uEps ε) (X ε)
    let S := fun i ε => bncdClosedPiece n Λ a vStar ε (X ε) i
    let ω := fun ε p => Real.log (Ω ε p)
    (∀ ε ∈ J, IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε)) →
    (∃ K > 0, ∀ ε ∈ J, ∀ i : Fin 6, ∀ p ∈ S i ε,
        K⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ K ∧ 0 ≤ r ε p ∧ r ε p ≤ K ∧ |φ ε p| ≤ K ∧
        (∀ f ∈ [r ε,φ ε,ω ε,Ω ε],
          (|partialU (S i ε) f p| + |partialV (S i ε) f p| ≤ K) ∧
          (δ ≤ p.2-p.1 →
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 → |((partialV (S i ε))^[j] f) p| ≤ K) ∧
            (∀ j : ℕ, j ≤ 2 → |partialU (S i ε) ((partialV (S i ε))^[j] f) p| ≤ K))) ∧
        (4 ≤ i.val → |((partialV (S i ε))^[3] (ω ε)) p| ≤ K)) →
    ∃ K > 0, ∀ ε ∈ J, ∀ p ∈ D ε,
      K⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ K ∧ 0 ≤ r ε p ∧ r ε p ≤ K ∧ |φ ε p| ≤ K ∧
      ∀ f ∈ [r ε,φ ε,ω ε,Ω ε],
        (|partialU (D ε) f p| + |partialV (D ε) f p| ≤ K) ∧
        (δ ≤ p.2-p.1 →
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 → |((partialV (D ε))^[j] f) p| ≤ K) ∧
          (∀ j : ℕ, j ≤ 2 → |partialU (D ε) ((partialV (D ε))^[j] f) p| ≤ K)) := by
  intro D S ω hsol hPieces
  obtain ⟨B,hB,hRows⟩ := hPieces
  have hr (ε : ℝ) (he : ε ∈ J) : uEps ε < X ε :=
    (lt_add_of_pos_right _ hδ).trans_le (hX ε he)
  have cover (ε : ℝ) (he : ε ∈ J) : (⋃ i, S i ε) = D ε :=
    (bncdThm_canonical_pieces (a := a) (X := X ε) hn hΛ hvStar (hJ he)).2.1
  have hreg (ε : ℝ) (he : ε ∈ J) (f : ℝ × ℝ → ℝ) (hf : f ∈ [r ε,φ ε,ω ε,Ω ε]) :
      ContDiffOn ℝ 3 f (D ε) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (hsol ε he).2.2.2.1.of_le (by norm_num)
    · exact (hsol ε he).2.2.2.2.1
    · exact (hsol ε he).2.2.1.log (fun p hp => ((hsol ε he).2.2.2.2.2.1 p hp).ne')
    · exact (hsol ε he).2.2.1
  obtain ⟨F,hF,hfirst⟩ := bncdThm_transfer_canonical_first_rows
    hn hΛ hvStar hJ ha hr hsol (by
      intro i
      refine ⟨B,hB,?_⟩
      intro ε he p hp f hf k j hj
      obtain ⟨hlo,hhi,hr0,hrB,hφ,hjet,_⟩ := hRows ε he i p (interior_subset hp)
      have hf' := (hjet f hf).1
      have horders : (k = 0 ∧ j = 0) ∨ (k = 0 ∧ j = 1) ∨ (k = 1 ∧ j = 0) := by omega
      rcases horders with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        simp only [Function.iterate_zero,id_eq,Function.iterate_one]
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl
        · rwa [abs_of_nonneg hr0]
        · exact hφ
        · have lo := Real.log_le_log (inv_pos.mpr hB) hlo
          have hi := Real.log_le_log ((inv_pos.mpr hB).trans_le hlo) hhi
          rw [Real.log_inv] at lo
          exact abs_le.mpr ⟨by linarith [Real.log_le_sub_one_of_pos hB],
            by linarith [Real.log_le_sub_one_of_pos hB]⟩
        · rwa [abs_of_pos ((inv_pos.mpr hB).trans_le hlo)]
      · linarith [abs_nonneg (partialU (S i ε) f p)]
      · linarith [abs_nonneg (partialV (S i ε) f p)])
  obtain ⟨A,hA,hambient⟩ := bncdThm_transfer_canonical_interior_rows (δ := δ)
    hn hΛ hvStar hJ ha hr hsol (by
      intro i
      refine ⟨B,hB,?_⟩
      intro ε he p hp hg f hf k hk j hj
      obtain ⟨hlo,hhi,hr0,hrB,hφ,hjet,_⟩ := hRows ε he i p (interior_subset hp)
      interval_cases k
      · cases j with
        | zero =>
          simp only [Function.iterate_zero,id_eq]
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl
          · rwa [abs_of_nonneg hr0]
          · exact hφ
          · have lo := Real.log_le_log (inv_pos.mpr hB) hlo
            have hi := Real.log_le_log ((inv_pos.mpr hB).trans_le hlo) hhi
            rw [Real.log_inv] at lo
            exact abs_le.mpr ⟨by linarith [Real.log_le_sub_one_of_pos hB],
              by linarith [Real.log_le_sub_one_of_pos hB]⟩
          · rwa [abs_of_pos ((inv_pos.mpr hB).trans_le hlo)]
        | succ j =>
          simpa only [Function.iterate_zero,id_eq] using
            ((hjet f hf).2 hg.le).1 (j+1) (by omega) (by omega)
      · simpa only [Function.iterate_one] using
          ((hjet f hf).2 hg.le).2 j (by omega))
  have hClosed (ε : ℝ) (he : ε ∈ J) (f : ℝ × ℝ → ℝ) (hf : f ∈ [r ε,φ ε,ω ε,Ω ε])
      (i j : ℕ) (hi : i ≤ 1) (hij : i+j ≤ 3) (p : ℝ × ℝ) (hp : p ∈ D ε)
      (hg : δ ≤ p.2-p.1) : |((partialU (D ε))^[i] ((partialV (D ε))^[j] f)) p| ≤ A := by
    let w := List.replicate i true ++ List.replicate j false
    have hw : w.length ≤ 3 := by simpa [w] using hij
    have eq : wordPartial (D ε) w f = (partialU (D ε))^[i] ((partialV (D ε))^[j] f) := by
      simp only [w,gt22_word_append,gt22_word_replicate,Loc4b.pd,
        ite_true,Bool.false_eq_true,ite_false]
    rw [← eq]
    refine bnc0907_close_clearance_rows (ha ε he) hδ (hX ε he) w hw (hreg ε he f hf) ?_ p hp hg
    intro q hq hgap
    rw [eq]
    exact hambient ε he q hq hgap f hf i hi j hij
  let K := max B (max (2*F) A)
  have hBK : B ≤ K := le_max_left _ _
  have hFK : 2*F ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hAK : A ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,hB.trans_le hBK,?_⟩
  intro ε he p hp
  obtain ⟨i,hi⟩ := mem_iUnion.mp ((cover ε he).symm ▸ hp)
  obtain ⟨hlo,hhi,hr0,hrB,hφ,_,_⟩ := hRows ε he i p hi
  refine ⟨(inv_anti₀ hB hBK).trans hlo,hhi.trans hBK,hr0,hrB.trans hBK,hφ.trans hBK,?_⟩
  intro f hf
  have hU := hfirst ε he p hp f hf 1 0 (by decide)
  have hV := hfirst ε he p hp f hf 0 1 (by decide)
  simp only [Function.iterate_zero,id_eq,Function.iterate_one] at hU hV
  refine ⟨(add_le_add hU hV).trans (by linarith),?_⟩
  intro hg
  exact ⟨fun j hj hj' => (hClosed ε he f hf 0 j (by decide) (by omega) p hp hg).trans hAK,
    fun j hj => by
      simpa only [Function.iterate_one] using
        (hClosed ε he f hf 1 j (by decide) (by omega) p hp hg).trans hAK⟩

/-- Graph node BNC09-07. On the fixed chart for the
compact parameter window, the full BNC-D and BNC-08 estimates control the
positive-radius bulk. Members outside the window keep their own chart.
The same retained family supplies the initial values and the compact
positive radial slope. -/
theorem bnc0907_bulk_at_compact_chart_of_full_inputs {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 κ C C_I εa εb ε₂ εStar : ℝ} {P : ℝ → Prop}
    (hΛ : Λ < 0) (huIn : uIn < 0) (hu1 : |uIn| < 1) (hV0 : 0 < V0)
    (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P))
    {Ω2 rbg φbg : ℝ × ℝ → ℝ}
    (hB0Bg :
    (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 rbg φbg ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => rbg (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φbg (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        rbg (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 rbg (u, b0VGamma n u) = 0 ∧
        φbg (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) rbg (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2) ∧
    (∀ p ∈ b0D uIn,
      partialV (b0D uIn) (fun q => rbg (toUV n q)) p = 1 / 2 + (|Λ| / 2) *
        ∫ u' in p.1..p.2, paperLapse n Ω2 (u',p.2) * rbg (toUV n (u',p.2)) ∧
      1 / 2 ≤ partialV (b0D uIn) (fun q => rbg (toUV n q)) p ∧
      (p.2 - p.1) / 2 ≤ rbg (toUV n p)) ∧
    (∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) rbg p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2)) ∧
    ((∀ p ∈ b0P n uIn V0 \ B0x287.gammaP n uIn, 0 < rbg p) ∧
      ∀ p ∈ regionExt uIn V0,
        rbg (p.1,0) ≤ rbg p ∧ |p.1| / 2 ≤ rbg (p.1,0) ∧ 0 < |p.1| / 2) ∧
    (∀ Vflat ∈ Ioc 0 V0,
      let rIn := gaugeF uIn rbg Vflat / 2
      let rBg := gaugeF uIn rbg V0 / 2
      (∀ ρ ∈ Icc 0 rIn, initialScalar n uIn V0 rbg φbg ρ =
        φbg (uIn,Function.invFunOn (gaugeF uIn rbg) (Icc (b0VGamma n uIn) V0) (2 * ρ))) ∧
      ContDiffOn ℝ 3 (initialScalar n uIn V0 rbg φbg) (Icc 0 rIn) ∧
      ContDiffOn ℝ 3 (initialScalar n uIn V0 rbg φbg) (Icc 0 rBg) ∧
      (Vflat < V0 → rIn < rBg) ∧
      derivWithin (initialScalar n uIn V0 rbg φbg) (Icc 0 rIn) 0 = b0c n / |uIn|) ∧
    (0 < C_I ∧ 0 < C ∧ (let D := toUV n '' regionII n Λ uIn
      let uC := fun V => uCurve (b0c n) Λ (b0vOfV n V)
      let dVa := fun p : ℝ × ℝ =>
        (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * b0c n ^ 2 - 1 / 2) *
          (|Λ| / (b0c n ^ 2 + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * b0c n ^ 2) *
            |p.1| ^ (b0c n ^ 2 + 2)
      let dU := partialU D
      let dV := partialV D
      let gammaQ := fun p => Ω2 p / dV rbg p
      let logQ := fun p => Real.log (Ω2 p)
      (∀ p ∈ D,
        -- `C0 estimates II`
        C_I⁻¹ * |p.1| ≤ rbg p ∧ rbg p ≤ C_I * |p.1| ∧
        C_I⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ 2))⁻¹ ≤ gammaQ p ∧
        gammaQ p ≤ C_I * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ 2))⁻¹ ∧
        C_I⁻¹ * (|p.1| ^ ((b0c n) ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ dV rbg p ∧
        dV rbg p ≤ C_I * (|p.1| ^ ((b0c n) ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
        C_I⁻¹ * |p.1| ^ ((b0c n) ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C_I * |p.1| ^ ((b0c n) ^ 2) ∧
        -- `du φ leading asymptotic`
        |dU φbg p - (b0c n / |p.1|)| ≤ C_I * |p.1| ^ (1 - b0alpha n) ∧
        -- `bound for dV φ II`
        |dV φbg p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ 2 + 1)) ∧
        |dU (dV φbg) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ 2)) ∧
        -- `bound for du Omega II`
        |dU logQ p| ≤ C_I * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV logQ p| + |dV logQ (uC p.2, p.2)| ≤
          C_I * (|p.1| ^ ((b0c n) ^ 2 + 1) + |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 r II`
        |dV (dV rbg) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ 2 + 3) +
          |p.1| ^ ((b0c n) ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 2)) ∧
        -- L.1732
        |dU (dU rbg) p| ≤ C_I * |p.1| ∧
        -- `bound for dV2 φ II`
        |Real.sqrt (rbg p) * dV (dV φbg) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ 2 + 5 / 2)) ∧
        |dU (dV (dV φbg)) p| ≤
          C_I * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ 2 + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV logQ) p| ≤ C_I * (|p.1| ^ ((b0c n) ^ 2) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV logQ) p| ≤
          C_I * (|p.1| ^ (2 * (b0c n) ^ 2 + 2) + |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of r II`
        |dU (dU (dV rbg)) p| ≤ C_I * |p.1| ^ ((b0c n) ^ 2) ∧
        |dU (dV (dV rbg)) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ 2 + 2) +
          |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ 2 + 1)) ∧
        -- `bound for dV3 r II`
        |dV (dV (dV rbg)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ 2 + 4) +
          |p.1| ^ ((b0c n) ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 3)) ∧
        -- `bound for dV3 φ II`
        |Real.sqrt (rbg p) * dV (dV (dV φbg)) p| ≤
          C_I * (|p.1| ^ (3 * (b0c n) ^ 2 + 7 / 2) + |p.2| ^ ((n : ℝ) - 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ 2 + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV logQ)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ 2 + 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 r II`
        |dV (dV (dV (dV rbg))) p| ≤ C_I * (|p.1| ^ (4 * (b0c n) ^ 2 + 5) +
          |p.1| ^ ((b0c n) ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3))) ∧
      (∀ p ∈ D,
        |rbg p+p.1/2| ≤ C_I*|p.1|^((b0c n)^2+2) ∧
        |dU rbg p+1/2| ≤ C_I*|p.1|^(2 : ℕ) ∧
        |dV rbg p-dVa p| ≤ C_I*|dVa p| *|p.1|^(2-b0alpha n)) ∧
      (let RI := B0.regionI n Λ uIn
       let thetaC := fun v =>
         let p := (uCurve (b0c n) Λ v,v)
         Real.sqrt (rbg (toUV n p))*partialV RI (φbg ∘ toUV n) p /
           partialV RI (rbg ∘ toUV n) p
       let phiC := fun u => φbg (u,b0VC n Λ u)
       let approx := phiA (b0c n) Λ thetaC phiC
       let psi := fun p : ℝ × ℝ => φbg p-approx (p.1,b0vOfV n p.2)
       (∀ p ∈ D,
         |approx (p.1,b0vOfV n p.2)+b0c n*Real.log (-p.1)-2*b0c n*Real.log 2| ≤
           C_I*|p.1|^(2-b0alpha n) ∧
         let E := regionIIRect n (b0c n) Λ uIn p.1 p.2
         (∫ W in b0VC n Λ p.1..p.2, (partialV E psi (p.1,W))^2)+
           (∫ u' in p.1..uC p.2, ∫ W in b0VC n Λ u'..p.2,
             |u'|⁻¹*(partialV E psi (u',W))^2) ≤
               |p.1|^(2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2))) ∧
       ∀ u ∈ Ico uIn 0, approx (u,Elem.b0vC n Λ u) = phiC u)) ∧
    (∀ p ∈ regionExt uIn V0,
        C⁻¹ * |Real.log (-p.1)| ≤ |φbg p| ∧ |φbg p| ≤ C * |Real.log (-p.1)| ∧
        C⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) φbg p| ∧
        |partialU (regionExt uIn V0) φbg p| ≤ C * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] φbg) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) φbg))) p| ≤
              C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |rbg p + p.1 / 2| ≤ C * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt uIn V0) rbg p + 1 / 2| ≤
          C * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt uIn V0) rbg p - κ / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          C * (|κ / 2 * |p.1| ^ (b0c n ^ 2 + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] rbg) p| ≤
          C * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt uIn V0) rbg p| ≤ C ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) rbg))) p| ≤
              C * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
        C⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C * |p.1| ^ (b0c n ^ 2) ∧
        |partialU (regionExt uIn V0) Ω2 p| ≤ C * |p.1| ^ (b0c n ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (Ω2 q))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (Ω2 q))))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)))) )
    {W : ℝ} (hW : 0 < W)
    (hWidth : ∀ ε ∈ Icc εa εb, W ≤ bnTildeV n uIn V0 Ω2 rbg ε V0) :
    ∀ {κ₁ : ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ} {Dmax : ℝ → Set (ℝ × ℝ)}
      {memberChart : ℝ → ℝ → ℝ},
    let Vcut := fun ε => Function.invFunOn (bnTildeV n uIn V0 Ω2 rbg ε) (Icc 0 V0) W
    let Oold := fun e => bnc09PhysicalConeLapse n uIn V0 e Ω2 rbg
    let chart := fun e => if e ∈ Icc εa εb then bnc01CommonCoordinate n (uEps εa/4)
      else memberChart e
    let X := fun e => chart e (Vcut e)
    let Jv := fun e => Icc (b0VGamma n (uEps e)) (Vcut e)
    let toXi := fun e (p : ℝ × ℝ) => (p.1,chart e p.2)
    let D := fun e => bnc04Domain uIn (uEps e) (X e)
    let Dv := fun e => (Icc uIn (uEps e) ×ˢ Jv e) ∩ toXi e ⁻¹' D e
    let Ωv := fun e (p : ℝ × ℝ) => Ω e (toXi e p) * derivWithin (chart e) (Jv e) p.2
    let rv := fun e p => r e (toXi e p)
    let φv := fun e p => φ e (toXi e p)
    let cone := fun e => {p : ℝ × ℝ | p.1 = uEps e ∧ p.2 ∈ Icc (uEps e) (X e)}
    let initialXi := fun e => {p ∈ D e | p.1=uIn}
    let initialV := fun e => {p ∈ Dv e | p.1=uIn}
    let inv := fun e => Function.invFunOn (chart e) (Icc (b0VGamma n (uEps e)) (Vcut e))
    let Ωd := fun e (p : ℝ × ℝ) =>
      derivWithin (inv e) (Icc (uEps e) (X e)) p.2 * Oold e (inv e p.2)
    let rd := fun e (p : ℝ × ℝ) => rbg (uEps e,inv e p.2)
    let φd := fun e (p : ℝ × ℝ) => (1-e)*φbg (uEps e,inv e p.2)
    ∀ (_hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      D ε ⊆ Dmax ε ∧
      IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ cone ε, Ω ε p=Ωd ε p ∧ r ε p=rd ε p ∧ φ ε p=φd ε p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p=1/2 ∧
        hawkingMass Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-(Elem.b0c n)*Real.log (-p.1))) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε),
        0 < partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p)),

    let J := Icc εa εb
    let S := fun i ε => bncdClosedPiece n Λ uIn (uEps εa/4) ε (X ε) i
    let ω := fun ε p => Real.log (Ω ε p)
    ∃ w₀ > 0, ∀ η ∈ Ioc 0 w₀,
    ∀ (_hBncD : (∃ K > 0, ∀ ε ∈ J, ∀ i : Fin 6, i.val < 4 → ∀ p ∈ S i ε,
        K⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ K ∧ 0 ≤ r ε p ∧ r ε p ≤ K ∧ |φ ε p| ≤ K ∧
        ∀ f ∈ [r ε,φ ε,ω ε,Ω ε],
          (|partialU (S i ε) f p| + |partialV (S i ε) f p| ≤ K) ∧
          (η/2 ≤ p.2-p.1 →
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 → |((partialV (S i ε))^[j] f) p| ≤ K) ∧
            (∀ j : ℕ, j ≤ 2 → |partialU (S i ε) ((partialV (S i ε))^[j] f) p| ≤ K))) ∧
      (∃ K > 0, ∀ ε ∈ J, ∀ i : Fin 6, ∀ p ∈ S i ε,
        K⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ K ∧ 0 ≤ r ε p ∧ r ε p ≤ K ∧ |φ ε p| ≤ K ∧
        (∀ f ∈ [r ε,φ ε,ω ε,Ω ε],
          (|partialU (S i ε) f p| + |partialV (S i ε) f p| ≤ K) ∧
          (η/2 ≤ p.2-p.1 →
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 → |((partialV (S i ε))^[j] f) p| ≤ K) ∧
            (∀ j : ℕ, j ≤ 2 → |partialU (S i ε) ((partialV (S i ε))^[j] f) p| ≤ K))) ∧
        (4 ≤ i.val → |((partialV (S i ε))^[3] (ω ε)) p| ≤ K)) ∧
      AntitoneOn (fun U : ℝ => U^(-20 : ℝ)) (Ioi 0) ∧
      (∀ ε ∈ J, |uEps ε|^(-20 : ℝ) ≤ (2 : ℝ)^(20/εa) ∧
        ∀ U, |uEps ε| ≤ U → U⁻¹ ≤ (2 : ℝ)^(1/εa) ∧
          U^(-(1/2 : ℝ)) ≤ (2 : ℝ)^(1/(2*εa)))),
    ∀ (_hBnc08Steps13 : ∃ B > 0, ∀ ε ∈ Icc εa εb, ∀ p ∈ D ε,
        |partialU (D ε) (partialU (D ε) (r ε)) p| ≤ B ∧
        |partialU (D ε) (partialU (D ε) (partialU (D ε) (r ε))) p| ≤ B ∧
        (η/2 < p.2-p.1 → |partialU (D ε) (partialU (D ε) (φ ε)) p| ≤ B) ∧
        |partialU (D ε) (partialU (D ε) (fun q => Real.log (Ω ε q))) p| ≤ B),
      ∃ m > 0, ∃ C > 0, ∃ L : NNReal, ∀ {ε₀ : ℝ} {εn : ℕ → ℝ},
      ε₀ ∈ Icc εa εb → (∀ n, εn n ∈ Icc εa εb) → Tendsto εn atTop (𝓝 ε₀) →
      let Dn := fun n => D (εn n)
      let S := fun n => Dn n ∩ {p : ℝ × ℝ | η/2 ≤ p.2-p.1}
      let ω := fun n p => Real.log (Ω (εn n) p)
      let y := fun n => partialU (Dn n) (partialU (Dn n) (φ (εn n)))
      let z := fun n => partialU (Dn n) (partialU (Dn n) (ω n))
    (∀ n p, p ∈ S n →
      C⁻¹ ≤ Ω (εn n) p ∧ m ≤ partialV (Dn n) (r (εn n)) p ∧ m*(η/2) ≤ r (εn n) p ∧
      ∀ f ∈ [Ω (εn n),r (εn n),φ (εn n),ω n], ∀ w : List Bool, w.length ≤ 2 →
        |wordPartial (Dn n) w f p| ≤ C) ∧
    (∀ n p, p ∈ S n →
      let G := -(partialU (Dn n) (r (εn n)) p * partialV (Dn n) (φ (εn n)) p +
        partialV (Dn n) (r (εn n)) p * partialU (Dn n) (φ (εn n)) p)/(2*r (εn n) p)
      partialU (Dn n) (partialV (Dn n) (r (εn n))) p ≤ 0 ∧
      partialV (Dn n) (y n) p =
        -(partialV (Dn n) (r (εn n)) p/(2*r (εn n) p))*y n p -
        (3*partialU (Dn n) (r (εn n)) p*G +
          partialU (Dn n) (partialU (Dn n) (r (εn n))) p*partialV (Dn n) (φ (εn n)) p +
          partialU (Dn n) (partialV (Dn n) (r (εn n))) p*partialU (Dn n) (φ (εn n)) p)/
          (2*r (εn n) p) ∧
      partialV (Dn n) (z n) p =
        -(y n p*partialV (Dn n) (φ (εn n)) p + partialU (Dn n) (φ (εn n)) p*G) +
          Λ/2*partialU (Dn n) (Ω (εn n)) p) ∧
    (∀ n,
      LipschitzOnWith L (partialV (Dn n) (partialV (Dn n) (φ (εn n)))) (S n) ∧
      LipschitzOnWith L (partialV (Dn n) (partialV (Dn n) (ω n))) (S n) ∧
      LipschitzOnWith L (partialU (Dn n) (partialV (Dn n) (ω n))) (S n) ∧
      LipschitzOnWith L (fun p =>
        -(partialU (Dn n) (r (εn n)) p*partialV (Dn n) (φ (εn n)) p+
          partialV (Dn n) (r (εn n)) p*partialU (Dn n) (φ (εn n)) p)/(2*r (εn n) p)) (S n) ∧
      LipschitzOnWith L (partialU (Dn n) (partialU (Dn n) (r (εn n)))) (S n) ∧
      LipschitzOnWith L (partialU (Dn n) (partialV (Dn n) (r (εn n)))) (S n) ∧
      LipschitzOnWith L (partialV (Dn n) (partialV (Dn n) (r (εn n)))) (S n)) ∧
    ∀ ε > 0, ∃ d > 0, ∀ᶠ n in atTop, ∀ p ∈ S n, ∀ q ∈ S n, dist p q < d →
      |y n p-y n q| < ε ∧ |z n p-z n q| < ε := by
  intro κ₁ Ω r φ Dmax memberChart Vcut Oold chart X Jv toXi D Dv Ωv rv φv cone initialXi initialV inv Ωd rd φd
    hBn05 J pieces ω
  have hfull := hBn05
  obtain ⟨_,_,hFamily⟩ := hBn05
  have hRange : J ⊆ Ioo 0 εStar := fun ε hε =>
    ⟨(hJ hε).1,(hJ hε).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  obtain ⟨hεa,hεb⟩ := bnc0901S_compact_upper hab hJ
  obtain ⟨d,hd,hGeometry,hWindow⟩ := bnc0906_window_at_compact_chart_of_full_bn05
    n hn Λ hΛ huIn hu1 hV0 hB0Bg hab hJ hW hWidth
    (κ₁ := κ₁) (Ω := Ω) (r := r) (φ := φ) (Dmax := Dmax) (memberChart := memberChart) hfull
  let H := bnc01CommonCoordinate n (uEps εa/4)
  let K := Icc (b0VGamma n uIn) V0
  let x := Function.invFunOn H K
  have hXeq (e : ℝ) (he : e ∈ J) : X e = H (Vcut e) := by
    have he' : e ∈ Icc εa εb := he
    simp only [X,chart,ite_eq_left he',H]
  have hEarly (e : ℝ) (he : e ∈ J) : uEps e ≤ uEps εa/4 := by
    have h := bn01_strictAntiOn.antitoneOn hεa (hJ he).1 he.1
    linarith [uEps_neg hεa]
  have hCht : uEps εa/4 < 0 := by linarith [uEps_neg hεa]
  have hCones (e : ℝ) (he : e ∈ J) : uEps e ∈ Ico uIn 0 :=
    ⟨by linarith [(hGeometry e he).1],uEps_neg (hJ he).1⟩
  have hExt (p : ℝ × ℝ) (hp : p ∈ regionExt uIn V0) :
      0 < partialV (regionExt uIn V0) rbg p :=
    (hB0Bg.2.2.1 p hp).2.trans_le (hB0Bg.2.2.1 p hp).1
  obtain ⟨hCut,hCutCont⟩ := bncdR_actual_cutoff_continuous hab hεa hV0 hW.le
    hCones hB0Bg.1.1 hExt hWidth
  have hHmono := (bnc01_common_smooth (n := n) (by omega : 1 ≤ n) hCht).2.1
  have hSpan (e : ℝ) (he : e ∈ J) : X e-uIn ≤ H V0-uIn := by
    rw [hXeq e he]
    exact sub_le_sub_right (hHmono.monotone (hCut he).2) uIn
  have hRange' : J ⊆ Ioo 0 (min εStar (eps1 uIn)) := by
    intro e he
    refine ⟨(hJ he).1,lt_min (hRange he).2 ?_⟩
    have h := (hJ he).2
    unfold bncFamilyCutoff at h
    exact h.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨m,hm,hRadius⟩ := bnc0907_compact_radius_of_prescribed_trace hn hΛ
    (E := J) (vStar := uEps εa/4) (Vcut := Vcut) (a₀ := fun t => -(b0c n)*Real.log (-t))
    (Ω := Ω) (r := r) (φ := φ) isCompact_Icc ⟨by linarith [neg_abs_le uIn],huIn⟩
    hV0 hCht hRange' hEarly hCut hCutCont hB0Bg.1.1
    (fun p hp => (hB0Bg.2.1 p hp).2.1) hExt
    (by
      intro e he
      have hf := hFamily e (hRange he)
      have sol := hf.2.1
      have center := hf.2.2.2.2.1
      change IsDoubleNullSolution 3 Λ (bnc04Domain uIn (uEps e) (X e)) (Ω e) (r e) (φ e) at sol
      rw [hXeq e he] at sol center
      exact ⟨sol,fun p hp =>
        let h := center p hp
        ⟨h.1,h.2.2.1,h.2.1,h.2.2.2.2⟩⟩)
    (by
      intro e he ξ hξ
      have hn₁ : 1 ≤ n := by omega
      have hOrder := (b0Vchart_neg (n := n) (hCones e he).2).trans_le (hCut he).1
      let I := Icc (b0VGamma n (uEps e)) (Vcut e)
      let F := Function.invFunOn H I
      have hChartCentre : H (b0VGamma n (uEps e)) = uEps e :=
        bnc01_common_centre hn₁ hCht (hEarly e he)
      have hLocal := (bnc01_common_compact_charts hn₁ hCht hOrder).1
      change IsIncrDiffeoOn 4 H F I (Icc (H (b0VGamma n (uEps e))) (H (Vcut e))) at hLocal
      rw [hChartCentre] at hLocal
      have hLeft := (b0Vchart_le_iff hn₁ huIn (hCones e he).2).mpr (hCones e he).1
      have hSub : I ⊆ K := Icc_subset_Icc hLeft (hCut he).2
      have hx : F ξ = x ξ := by
        have hMaps : F ξ ∈ K := hSub (hLocal.mapsTo_inv hξ)
        calc
          F ξ = x (H (F ξ)) := (hHmono.injective.injOn.leftInvOn_invFunOn hMaps).symm
          _ = x ξ := congrArg x (hLocal.rightInvOn hξ)
      have he' : e ∈ Icc εa εb := he
      have hInv : inv e = F := by simp only [inv,chart,ite_eq_left he',H,F,I]
      have hIn : (uEps e,ξ) ∈ cone e := by
        change _ = _ ∧ ξ ∈ Icc (uEps e) (X e)
        rw [hXeq e he]
        exact ⟨rfl,hξ⟩
      have hTrace := ((hFamily e (hRange he)).2.2.2.1 _ hIn).2.1
      change r e (uEps e,ξ) = rbg (uEps e,inv e ξ) at hTrace
      exact hTrace.trans (by rw [hInv,hx]))
  have hR (e : ℝ) (he : e ∈ J) (p : ℝ × ℝ) (hp : p ∈ D e) :
      m ≤ partialV (D e) (r e) p ∧ m*(p.2-p.1) ≤ r e p ∧
      ∀ s > 0, s ≤ p.2-p.1 → m*s ≤ r e p := by
    change p ∈ bnc04Domain uIn (uEps e) (X e) at hp
    rw [hXeq e he] at hp
    simp only [D,hXeq e he]
    exact hRadius e he p hp
  have hGeneral (ε : ℝ) (he : ε ∈ J) :
      IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) := (hFamily ε (hRange he)).2.1
  have hLeft (ε : ℝ) (he : ε ∈ J) : uIn < uEps ε := by linarith [(hGeometry ε he).1]
  have hStar : uEps εa/4 < 0 := by linarith [uEps_neg hεa]
  refine ⟨d/2,half_pos hd,?_⟩
  intro η hη hBncD hBnc08Steps13
  let δL := 2*η
  have hδLsmall : δL ∈ Ioc 0 d :=
    ⟨by dsimp [δL]; linarith [hη.1],by dsimp [δL]; linarith [hη.2]⟩
  have hδL : δL ≤ uEps εb-uIn := by linarith [hδLsmall.2,(hGeometry εb ⟨hab,le_rfl⟩).1]
  have hsmall : η ≤ δL/2 := by dsimp [δL]; linarith
  have hMargin (ε : ℝ) (he : ε ∈ J) : uEps ε+η ≤ X ε := by linarith [(hGeometry ε he).2,hη.2]
  have hHalf (ε : ℝ) (he : ε ∈ J) : uEps ε+η/2 ≤ X ε := by linarith [hMargin ε he,hη.1]
  obtain ⟨K,hK,hOut⟩ := ambient_piece_bounds (δ := η/2) hn hΛ hStar
    (fun ε he => ⟨(hJ he).1,he.2.trans_lt hεb⟩) (half_pos hη.1) hLeft hHalf hGeneral
    hBncD.2.1
  obtain ⟨B,_,hIn⟩ := hBnc08Steps13
  obtain ⟨C,hC,L,hBulk⟩ := bnc0907_selected_bulk_from_ambient_estimates
    (Λ := Λ) (a := uIn) (T := H V0-uIn) (B := B) (half_pos hη.1) hm hK
  refine ⟨m,hm,C,hC,L,?_⟩
  intro ε₀ εn hε₀ hmem hεn Dn S ω y z
  have hθ : η ∈ Ioc 0 d := ⟨hη.1,by linarith [hη.2]⟩
  have hs : η ∈ Ioo 0 (uEps εb-uIn) :=
    ⟨hη.1,by linarith [hη.2,(hGeometry εb ⟨hab,le_rfl⟩).1]⟩
  have hWindow := hWindow δL hδLsmall η hθ η hs hε₀ hmem hεn
  let cn := fun n => uEps (εn n)
  have hsol (n : ℕ) : IsDoubleNullSolution 3 Λ (Dn n) (Ω (εn n)) (r (εn n)) (φ (εn n)) :=
    (hFamily _ (hRange (hmem n))).2.1
  have hleft (n : ℕ) : uIn < cn n := hLeft _ (hmem n)
  have htop (n : ℕ) : cn n ≤ 0 := (uEps_neg (hRange (hmem n)).1).le
  have hright (n : ℕ) : cn n+η/2 ≤ X (εn n) := by
    have hx := hMargin (εn n) (hmem n)
    change cn n+η ≤ X (εn n) at hx
    linarith [hη.1]
  have clamp (n : ℕ) : MapsTo (fun u : ℝ => (min u (cn n),min u (cn n)+η/2))
      (Icc uIn 0) (Dn n) := by
    intro u hu
    have huc : min u (cn n) ≤ cn n := min_le_right _ _
    exact ⟨le_min hu.1 (hleft n).le,huc,le_add_of_nonneg_right (half_pos hη.1).le,
      (add_le_add huc (le_refl (η/2))).trans (hright n)⟩
  have hClampCont (n : ℕ) : Continuous (fun u : ℝ => (min u (cn n),min u (cn n)+η/2)) :=
    (continuous_id.min continuous_const).prodMk
      ((continuous_id.min continuous_const).add continuous_const)
  have hy (n : ℕ) : ContinuousOn (y n) (Dn n) := by
    change ContinuousOn (wordPartial (Dn n) [true,true] (φ (εn n))) (Dn n)
    exact (Gt10Ck.contDiffOn_wordPartial (hsol n).2.1 [true,true] 0
      ((hsol n).2.2.2.2.1.of_le (by norm_num))).continuousOn
  have hz (n : ℕ) : ContinuousOn (z n) (Dn n) := by
    have cw : ContDiffOn ℝ 3 (ω n) (Dn n) := (hsol n).2.2.1.log
      (fun q hq => ((hsol n).2.2.2.2.2.1 q hq).ne')
    change ContinuousOn (wordPartial (Dn n) [true,true] (ω n)) (Dn n)
    exact (Gt10Ck.contDiffOn_wordPartial (hsol n).2.1 [true,true] 0
      (cw.of_le (by norm_num))).continuousOn
  obtain ⟨lY,lZ⟩ := bnc0907_extended_initial_limits_of_bnc0906 hRange hε₀ hmem hεn
    hη.1 hsmall hδL hMargin hfull hWindow
  let y₀ := fun u : ℝ => partialU (D ε₀) (partialU (D ε₀) (φ ε₀)) (u,u+η/2)
  let z₀ := fun u : ℝ => partialU (D ε₀)
    (partialU (D ε₀) (fun p => Real.log (Ω ε₀ p))) (u,u+η/2)
  have initial := bnc0907_moving_initial_pair (a := uIn) (c := uEps ε₀)
    (Y := fun n u => y n (u,u+η/2)) (W := fun n u => z n (u,u+η/2))
    (Y₀ := y₀) (W₀ := z₀) htop
    (fun n => (hy n).comp (hClampCont n).continuousOn (clamp n))
    (fun n => (hz n).comp (hClampCont n).continuousOn (clamp n)) lY lZ
  have hIncoming (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ Dn n) :
      |partialU (Dn n) (partialU (Dn n) (r (εn n))) p| ≤ B ∧
      |partialU (Dn n) (partialU (Dn n) (partialU (Dn n) (r (εn n)))) p| ≤ B ∧
      (η/2 ≤ p.2-p.1 → |y n p| ≤ B) ∧ |z n p| ≤ B := by
    obtain ⟨hr2,hr3,hφ2,hω2⟩ := hIn _ (hmem n) p hp
    exact ⟨hr2,hr3,fun hgap =>
      bnc0907_close_clearance_rows (hleft n) (half_pos hη.1) (hright n)
        [true,true] (by decide) (hsol n).2.2.2.2.1
        (fun q hq hg => (hIn _ (hmem n) q hq).2.2.1 hg) p hp hgap,hω2⟩
  obtain ⟨hBounds,hLipschitz,hModulus⟩ := hBulk
    hleft hright (fun n => hSpan _ (hmem n)) hsol
    (fun n p hp => ⟨(hR _ (hmem n) p hp).1,(hR _ (hmem n) p hp).2.1⟩)
    (fun n => hOut _ (hmem n)) hIncoming
    (fun ε he => by
      obtain ⟨d,hd,hinit⟩ := initial ε he
      exact ⟨d,hd,Eventually.of_forall hinit⟩)
  refine ⟨hBounds,?_,hLipschitz,hModulus⟩
  intro n p hp
  have hright' : cn n < X (εn n) := (lt_add_of_pos_right _ (half_pos hη.1)).trans_le (hright n)
  exact bnc0907_bulk_transport_identities hΛ.le (hsol n)
    (Cext206.bn17_mem_closure_interior (hleft n) hright') hp.1
    ((mul_pos hm (half_pos hη.1)).trans_le (hBounds n p hp).2.2.1)

end CriticalCollapse.BnChainD
