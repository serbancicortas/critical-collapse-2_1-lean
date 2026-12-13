module

public import CriticalCollapse.Proofs.BnChainA.MassConeTransport
public import CriticalCollapse.Proofs.BnChainB.ForwardConeMass
public import CriticalCollapse.Proofs.B0ChainC.PositiveWithin

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set B0 B0x287 B0ChainB DoubleNull Elem CextO

/-- Graph node BN-04/route-mgthm (BRANCH-NEGATIVE L.104–129,148–149).
The physical cone used in the mass calculation and the prescribed area
datum use the same radius inverse. Derive injectivity of the radius
from the background paper-chart slope and exterior slope, using the
original closed cone intervals. -/
theorem bn04_forwardDatum_eqOn_backgroundCone
    {n : ℕ} {Λ uIn V0 ε : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hn : 4 ≤ n) (hu : uIn < 0) (hV0 : 0 < V0) (ha : uEps ε ∈ Ico uIn 0)
    (hsol : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ)
    (hmono : ∀ p ∈ b0D uIn, 1/2 ≤ partialV (b0D uIn) (r ∘ toUV n) p)
    (hpositive : ∀ V ∈ Icc 0 V0, 0 < partialV (b0P n uIn V0) r (uEps ε,V))
    (hR0 : r (uEps ε,b0VGamma n (uEps ε)) = 0) :
    EqOn (forwardDatum n r φ V0 ε)
      (fun ρ => (1-ε)*initialScalar n (uEps ε) V0 r φ ρ)
      (Icc 0 (forwardRadius r V0 ε)) := by
  let a := uEps ε
  let L := b0VGamma n a
  let DB := b0P n uIn V0
  have hn1 : 1 ≤ n := by omega
  have hLV : L < V0 := (b0Vchart_neg (n := n) ha.2).trans hV0
  have hcone : ∀ t ∈ Icc L V0, (a,t) ∈ DB :=
    fun t ht => ⟨ha.1,ha.2,ht.1,ht.2⟩
  obtain ⟨_,hderV,_⟩ := Prio9.bn06_backgroundChart hn hu hV0 hsol
  have hpI (v : ℝ) (hv : v ∈ Ico a 0) : (a,v) ∈ b0D uIn := ⟨ha.1,hv.1,hv.2⟩
  have hpos : ∀ V ∈ Icc L V0, 0 < partialV DB r (a,V) := by
    intro V hV
    by_cases hnV : V < 0
    · let v := b0vOfV n V
      have hv : v < 0 := b0vOfV_neg hnV
      have he : b0Vchart n v = V := b0Vchart_b0vOfV hn1 hnV
      have hva : a ≤ v := (b0Vchart_le_iff hn1 ha.2 hv).mp (by rw [he]; exact hV.1)
      have hd := hderV (a,v) (hpI v ⟨hva,hv⟩)
      change partialV (b0D uIn) (r ∘ toUV n) (a,v) = partialV DB r (a,b0Vchart n v) /
        (2*(n:ℝ)*|b0Vchart n v|^(2*(n:ℝ)-1)) at hd
      rw [he] at hd
      have hf : 0 < partialV (b0D uIn) (r ∘ toUV n) (a,v) := by linarith [hmono (a,v) (hpI v ⟨hva,hv⟩)]
      rw [hd] at hf
      have hJ := (CovRootA.centreChartJacobian hn hv).1
      change 0 < 2*(n:ℝ)*|b0Vchart n v|^(2*(n:ℝ)-1) at hJ
      rw [he] at hJ
      exact (div_pos_iff_of_pos_right hJ).mp hf
    · exact hpositive V ⟨le_of_not_gt hnV,hV.2⟩
  have hrad := hsol.2.2.2.1.differentiableOn (by norm_num)
  have hD : ∀ V ∈ Icc L V0,
      HasDerivWithinAt (fun s => r (a,s)) (partialV DB r (a,V)) (Icc L V0) V :=
    fun V hV => GammaCe.trace_hasDerivWithinAt hcone (hrad _ (hcone V hV))
  have hcont : ContinuousOn (fun V => r (a,V)) (Icc L V0) :=
    hsol.2.2.2.1.continuousOn.comp
    (continuousOn_const.prodMk continuousOn_id) hcone
  have hm : StrictMonoOn (fun V => r (a,V)) (Icc L V0) :=
    Model2.strictMonoOn_of_derivWithin_pos ordConnected_Icc hcont
    (fun V hV => by rw [(hD V hV).derivWithin (uniqueDiffOn_Icc hLV V hV)]; exact hpos V hV)
  exact bn04_forwardDatum_eqOn_scaledInitialScalar hV0 hcont hR0 hm.injOn

end CriticalCollapse.BnChainB
