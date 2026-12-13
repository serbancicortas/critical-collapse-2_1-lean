module

public import CriticalCollapse.Proofs.RrChainD.FamiliesPropagation
public import CriticalCollapse.Proofs.RrChainD.Width
public import CriticalCollapse.Proofs.MiscBGB.JacobianChart

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Gt36 BdFam

/-- Graph node RR-65-6, uniform six-family assembly (BDFAM-CLOSE section
2.5). The source integral defines the chart and its inverse; the full
Jacobian predecessor proves the inverse range and both width conversions.
All six first-strip rows, all sharp and weaker slopes, all four BD-V
clauses, and both strip/boundary clauses of each k-free predecessor are
retained. The threshold and coefficient precede the index containing the
cone and epsilon. The closed-chart theorem explicitly assumes
that the actual solution is realized on the first strip. -/
theorem rr656_sixFamilies_of_closedCharts
    {J : Type*} {n : ℕ} (hn : 4 ≤ n)
    {D De : J → Set (ℝ × ℝ)} {I : J → Set ℝ} {S1 : J → Set (ℝ × ℝ)}
    {O r phi Oe re phie : J → ℝ × ℝ → ℝ}
    {eps V : J → ℝ} {gammaTrace : J → ℝ → ℝ}
    {c L eta alpha C4 C6 KV kappa At epsBD : ℝ}
    (hC4 : 0 ≤ C4) (hC6 : 0 ≤ C6) (hKV : 0 ≤ KV)
    (hkappa : 0 ≤ kappa) (hAt : 1 ≤ At) (heBD : 0 < epsBD) :
    let chi : J → ℝ → ℝ := fun j =>
      MiscBGB.stripOutgoingCoordinate (Elem.uEps (eps j)) c (eps j) (gammaTrace j)
    let Ve : J → ℝ := fun j => chi j (V j)
    let inverse : J → ℝ → ℝ := fun j => Function.invFunOn (chi j) (Icc (V j) 0)
    ∀ (_hu : ∀ j u, u ∈ I j → u < 0 ∧ |u| ≤ 1)
      (_hV : ∀ j, V j ≤ 0)
      (_hPair : ∀ j u, u ∈ I j → (u, V j) ∈ S1 j)
      (_hsol : ∀ j, IsDoubleNullSolution 3 L (D j) (O j) (r j) (phi j))
      (_hsole : ∀ j, IsDoubleNullSolution 3 L (De j) (Oe j) (re j) (phie j))
      (_hv : ∀ j p, p ∈ D j → 0 < partialV (D j) (r j) p)
      (_hve : ∀ j p, p ∈ De j → 0 < partialV (De j) (re j) p)
      (_hDomain : ∀ j u, u ∈ I j → ∀ x ∈ Icc (V j) 0, (u, x) ∈ D j)
      (_hDomaine : ∀ j u, u ∈ I j → ∀ x ∈ Icc (Ve j) 0, (u, x) ∈ De j)
      (_hTildeVComparability : ∀ j z, z ∈ Icc (V j) 0 →
        HasDerivWithinAt (chi j)
          ((2 * |Elem.uEps (eps j)| ^ (c ^ 2) / gammaTrace j z) ^ (eps j * (2 - eps j)))
          (Icc (V j) 0) z ∧
        At⁻¹ * (4 : ℝ) ^ (-(c ^ 2 + 2)) ≤
          (2 * |Elem.uEps (eps j)| ^ (c ^ 2) / gammaTrace j z) ^ (eps j * (2 - eps j)) ∧
        (2 * |Elem.uEps (eps j)| ^ (c ^ 2) / gammaTrace j z) ^ (eps j * (2 - eps j)) ≤ 4 * At)
      (_hBDV : ∀ j,
        |V j| ≤ KV * |Elem.uEps (eps j)| ^ (1 / (n : ℝ)) ∧
        |V j| ^ n ≤ 2 * KV ^ n * |Elem.uEps (eps j)| ^ ((c ^ 2 + 2) / 2) ∧
        |V j| ^ (2 * n) ≤ 4 * KV ^ (2 * n) * |Elem.uEps (eps j)| ^ (c ^ 2 + 2) ∧
        |Ve j| ≤ kappa * |V j|)
    (_hS2K20 : ∀ j, ∀ t ∈ (I j),
      (∀ q : BdFam.KFamily,
        (∀ z ∈ Icc (Ve j) 0, |partialV (De j) (q.value (De j) (Oe j) (re j) (phie j)) (t, z)| ≤ C6 * |t| ^ (-12 : ℝ)) ∧
        (∀ z ∈ Icc (V j) 0, |partialV (D j) (q.value (D j) (O j) (r j) (phi j)) (t, z)| ≤ C6 * |t| ^ (-12 : ℝ))) ∧
      (∀ q : BdFam.KFamily,
        (∀ z ∈ Icc (Ve j) 0, |partialV (De j) (q.value (De j) (Oe j) (re j) (phie j)) (t, z)| ≤ C6 * |t| ^ (-20 : ℝ)) ∧
        (∀ z ∈ Icc (V j) 0, |partialV (D j) (q.value (D j) (O j) (r j) (phi j)) (t, z)| ≤ C6 * |t| ^ (-20 : ℝ))) ∧
      (∀ q : BdFam.KFamily,
        (∀ z ∈ Icc (Ve j) 0, |partialV (De j) (q.value (De j) (Oe j) (re j) (phie j)) (t, z)| ≤ C6 * |t| ^ (-100 : ℝ)) ∧
        (∀ z ∈ Icc (V j) 0, |partialV (D j) (q.value (D j) (O j) (r j) (phi j)) (t, z)| ≤ C6 * |t| ^ (-100 : ℝ))))
    (_hRIIE1BD : ∀ j t z, (t, z) ∈ (S1 j) →
      (∀ i : Fin 3,
        |(BdBondi.radial (De j) (re j))^[i.val] (bondiGamma (De j) (Oe j) (re j)) (t, (chi j) z) -
          (BdBondi.radial (D j) (r j))^[i.val] (bondiGamma (D j) (O j) (r j)) (t, z)| ≤
          C4 * (eps j) * |t| ^ (-2 - (i.val : ℝ) - eta) + C4 * (eps j) * |z| * |t| ^ (-10 : ℝ)) ∧
      |bondiGammabar (De j) (re j) (t, (chi j) z) - bondiGammabar (D j) (r j) (t, z)| ≤ C4 * (eps j) * |t| ^ (2 - eta) ∧
      (∀ k : Fin 2,
        |(BdBondi.radial (De j) (re j))^[k.val + 1] (bondiGammabar (De j) (re j)) (t, (chi j) z) -
          (BdBondi.radial (D j) (r j))^[k.val + 1] (bondiGammabar (D j) (r j)) (t, z)| ≤
          C4 * (eps j) * |t| ^ (-(k.val + 1 : ℝ) - eta) + C4 * (eps j) * |z| * |t| ^ (-10 : ℝ)) ∧
      (∀ k : Fin 2,
        |(BdBondi.radial (De j) (re j))^[k.val + 1] (phie j) (t, (chi j) z) -
          (1 - (eps j)) * (BdBondi.radial (D j) (r j))^[k.val + 1] (phi j) (t, z)| ≤
          C4 * (eps j) * |t| ^ (-(k.val + 1 : ℝ) - eta) + C4 * (eps j) * |z| * |t| ^ (-10 : ℝ)) ∧
      |partialU (De j) (phie j) (t, (chi j) z) - (1 - (eps j)) * partialU (D j) (phi j) (t, z)| ≤
        C4 * (eps j) * |t| ^ (1 - alpha - eta) ∧
      |BdBondi.radial (De j) (re j) (partialU (De j) (phie j)) (t, (chi j) z) -
        (1 - (eps j)) * BdBondi.radial (D j) (r j) (partialU (D j) (phi j)) (t, z)| ≤
        C4 * (eps j) * |t| ^ (-2 - eta) + C4 * (eps j) * |z| * |t| ^ (-10 : ℝ))
    (_hBDGbar : ∀ j, 0 < eps j → eps j ≤ epsBD →
      (∀ u ∈ I j, ∀ w ∈ Icc (Ve j) 0,
        |bondiGammabar (De j) (re j) (u, w) -
          bondiGammabar (D j) (r j) (u, inverse j w)| ≤
          (C4 + 1) * eps j * |u| ^ (2 - eta)) ∧
      (∀ u ∈ I j, |bondiGammabar (De j) (re j) (u, 0) -
          bondiGammabar (D j) (r j) (u, 0)| ≤
          (C4 + 1) * eps j * |u| ^ (2 - eta)))
    (_hBDNphi : ∀ j, 0 < eps j → eps j ≤ epsBD →
      (∀ u ∈ I j, ∀ w ∈ Icc (Ve j) 0,
        |partialU (De j) (phie j) (u, w) -
          (1 - eps j) * partialU (D j) (phi j) (u, inverse j w)| ≤
          (C4 + 1) * eps j * |u| ^ (1 - alpha - eta)) ∧
      (∀ u ∈ I j, |partialU (De j) (phie j) (u, 0) -
          (1 - eps j) * partialU (D j) (phi j) (u, 0)| ≤
          (C4 + 1) * eps j * |u| ^ (1 - alpha - eta))),
    ∃ epsSmall > 0, epsSmall ≤ min epsBD 1 ∧ ∃ C > 0,
      ∀ j, 0 < eps j → eps j ≤ epsSmall → ∀ u ∈ I j, ∀ w ∈ Icc (Ve j) 0,
      (∀ i : Fin 3,
        |(BdBondi.radial (De j) (re j))^[i.val] (bondiGamma (De j) (Oe j) (re j)) (u, w) -
          (BdBondi.radial (D j) (r j))^[i.val] (bondiGamma (D j) (O j) (r j)) (u, inverse j w)| ≤
          C * eps j * (|u| ^ (-2 - (i.val : ℝ) - eta) + |Ve j| ^ ((1 : ℝ) / 2) * |u| ^ (-20 : ℝ))) ∧
      |bondiGammabar (De j) (re j) (u, w) - bondiGammabar (D j) (r j) (u, inverse j w)| ≤
        C * eps j * |u| ^ (2 - eta) ∧
      (∀ k : Fin 2,
        |(BdBondi.radial (De j) (re j))^[k.val + 1] (bondiGammabar (De j) (re j)) (u, w) -
          (BdBondi.radial (D j) (r j))^[k.val + 1] (bondiGammabar (D j) (r j)) (u, inverse j w)| ≤
          C * eps j * (|u| ^ (-(k.val + 1 : ℝ) - eta) + |Ve j| ^ ((1 : ℝ) / 2) * |u| ^ (-20 : ℝ))) ∧
      (∀ k : Fin 2,
        |(BdBondi.radial (De j) (re j))^[k.val + 1] (phie j) (u, w) -
          (1 - eps j) * (BdBondi.radial (D j) (r j))^[k.val + 1] (phi j) (u, inverse j w)| ≤
          C * eps j * (|u| ^ (-(k.val + 1 : ℝ) - eta) + |Ve j| ^ ((1 : ℝ) / 2) * |u| ^ (-20 : ℝ))) ∧
      |partialU (De j) (phie j) (u, w) - (1 - eps j) * partialU (D j) (phi j) (u, inverse j w)| ≤
        C * eps j * |u| ^ (1 - alpha - eta) ∧
      |BdBondi.radial (De j) (re j) (partialU (De j) (phie j)) (u, w) -
        (1 - eps j) * BdBondi.radial (D j) (r j) (partialU (D j) (phi j)) (u, inverse j w)| ≤
        C * eps j * (|u| ^ (-2 - eta) + |Ve j| ^ ((1 : ℝ) / 2) * |u| ^ (-20 : ℝ)) := by
  dsimp only
  intro hu hV hPair hsol hsole hv hve hDomain hDomaine hTildeVComparability hBDV
    hS2K20 hRIIE1BD hBDGbar hBDNphi
  let chi : J → ℝ → ℝ := fun j =>
    MiscBGB.stripOutgoingCoordinate (Elem.uEps (eps j)) c (eps j) (gammaTrace j)
  let Ve : J → ℝ := fun j => chi j (V j)
  let inverse : J → ℝ → ℝ := fun j => Function.invFunOn (chi j) (Icc (V j) 0)
  let lo := At⁻¹ * (4 : ℝ) ^ (-(c ^ 2 + 2))
  have hlo : 0 < lo := by dsimp [lo]; positivity
  let Q := lo ^ (-(1 : ℝ) / 2)
  let CK := C4 + (C4 + C6 * (kappa + 1)) * Q
  let C := max (CK + 1) (C4 + 1)
  have hQ : 0 ≤ Q := Real.rpow_nonneg hlo.le _
  have hCK : 0 ≤ CK := by dsimp [CK]; positivity
  have hC : 0 < C := (by positivity : 0 < CK + 1).trans_le (le_max_left _ _)
  have hKC : CK ≤ C := (by linarith : CK ≤ CK + 1).trans (le_max_left _ _)
  have hGC : C4 + 1 ≤ C := le_max_right _ _
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨et, het, het1, hthin⟩ := rr656_uniformThinness hKV
    (show 0 < 1 / (n : ℝ) by positivity)
  refine ⟨min epsBD et, lt_min heBD het, min_le_min le_rfl het1, C, hC, ?_⟩
  intro j heps hcut u huI w hw
  have he : eps j ≤ epsBD := hcut.trans (min_le_left _ _)
  have he1 : eps j ≤ 1 := (hcut.trans (min_le_right _ _)).trans het1
  have hCJ := MiscBGB.stripOutgoingCoordinate_inverse_of_jacobian (hV j) hlo
    (fun z hz => ⟨(hTildeVComparability j z hz).1, (hTildeVComparability j z hz).2.1⟩)
  have hrange : inverse j w ∈ Icc (V j) 0 := (hCJ.2.2.2 w hw).1
  have hlow : lo * |V j| ≤ |Ve j| := by
    have hd : ∀ z ∈ Icc (V j) 0,
        HasDerivWithinAt (chi j)
          ((2 * |Elem.uEps (eps j)| ^ (c ^ 2) / gammaTrace j z) ^ (eps j * (2 - eps j)))
          (Icc (V j) 0) z := fun z hz => (hTildeVComparability j z hz).1
    have hb : ∀ z ∈ Icc (V j) 0,
        lo ≤ (2 * |Elem.uEps (eps j)| ^ (c ^ 2) / gammaTrace j z) ^ (eps j * (2 - eps j)) :=
      fun z hz => (hTildeVComparability j z hz).2.1
    have hc : ContinuousOn (chi j) (Icc (V j) 0) :=
      fun z hz => (hd z hz).continuousWithinAt
    have hdAt : ∀ z ∈ interior (Icc (V j) 0), HasDerivAt (chi j)
        ((2 * |Elem.uEps (eps j)| ^ (c ^ 2) / gammaTrace j z) ^ (eps j * (2 - eps j))) z :=
      fun z hz => (hd z (interior_subset hz)).hasDerivAt (mem_interior_iff_mem_nhds.mp hz)
    have hvar := Convex.mul_sub_le_image_sub_of_le_deriv
      (convex_Icc (V j) 0) hc
      (fun z hz => (hdAt z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => by rw [(hdAt z hz).deriv]; exact hb z (interior_subset hz))
      (V j) (left_mem_Icc.mpr (hV j)) 0 (right_mem_Icc.mpr (hV j)) (hV j)
    have hzero : chi j 0 = 0 := MiscBGB.stripOutgoingCoordinate_zero _ _ _ _
    rw [hzero] at hvar
    rw [abs_of_nonpos (hV j), abs_of_nonpos hCJ.1]
    change lo * -(V j) ≤ -(chi j (V j))
    linarith only [hvar]
  have hcomp : Real.sqrt |V j| ≤ Q * |Ve j| ^ ((1 : ℝ) / 2) := rr656_widthSquareRoot hlo hlow
  have ht : Real.sqrt |V j| ≤ eps j :=
    hthin (eps j) heps (hcut.trans (min_le_right _ _)) _ (hBDV j).1
  have hk := rr656_kFamilies_of_closedCharts (hsol j) (hsole j) (hv j) (hve j)
    (hDomain j u huI) (hDomaine j u huI) huI (hPair j u huI) rfl rfl
    (abs_pos.mpr (hu j u huI).1.ne) (hu j u huI).2 heps.le he1
    hC4 hC6 hkappa hQ hw hrange (hBDV j).2.2.2 ht hcomp (hS2K20 j) (hRIIE1BD j)
  have hk' : ∀ q : BdFam.KFamily,
      |q.value (De j) (Oe j) (re j) (phie j) (u, w) -
        q.scale (eps j) * q.value (D j) (O j) (r j) (phi j) (u, inverse j w)| ≤
      C * eps j * (|u| ^ (-q.weight - eta) + |Ve j| ^ ((1 : ℝ) / 2) * |u| ^ (-20 : ℝ)) := by
    intro q
    exact (hk q).trans (by gcongr)
  refine ⟨?_, ((hBDGbar j heps he).1 u huI w hw).trans (by gcongr), ?_, ?_,
    ((hBDNphi j heps he).1 u huI w hw).trans (by gcongr), ?_⟩
  · intro i
    simpa only [BdFam.KFamily.value, BdFam.KFamily.scale, BdFam.KFamily.weight, one_mul,
      neg_add_rev, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hk' (.gamma i)
  · intro k
    simpa only [BdFam.KFamily.value, BdFam.KFamily.scale, BdFam.KFamily.weight, one_mul] using hk' (.gammabar k)
  · intro k
    simpa only [BdFam.KFamily.value, BdFam.KFamily.scale, BdFam.KFamily.weight] using hk' (.scalar k)
  · simpa only [BdFam.KFamily.value, BdFam.KFamily.scale, BdFam.KFamily.weight] using hk' .radialNull

end CriticalCollapse.RrChainD
