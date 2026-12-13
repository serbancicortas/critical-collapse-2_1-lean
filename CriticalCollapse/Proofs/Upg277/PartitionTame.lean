module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Upg277
open Set Finset

/-- Graph node C3-UPG(iv), Faà di Bruno bookkeeping
(619–622): a block and all the other nonempty
blocks occupy at most n slots. -/
theorem c3Upg_partition_size_add_length {n : ℕ} (c : OrderedFinpartition n)
    (i : Fin c.length) : c.partSize i+c.length ≤ n+1 := by
  have hs : ∑ j, c.partSize j=n := by
    simpa only [Fintype.card_sigma,Fintype.card_fin] using Fintype.card_congr c.equivSigma
  have he : ∑ j ∈ univ.erase i, 1 ≤ ∑ j ∈ univ.erase i, c.partSize j :=
    sum_le_sum (fun j _ => c.partSize_pos j)
  have hcard : (univ.erase i).card+1=c.length := by
    simp only [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    have hi := i.isLt
    omega
  have hsum := sum_erase_add univ (fun j => c.partSize j) (mem_univ i)
  simp only [sum_const_nat] at he
  omega

/-- Graph node C3-UPG(iv), top derivative bookkeeping
(619–622): an n-block partition has only singleton
blocks; thus its top outer derivative is multiplied only by first
derivatives of the chart. -/
theorem c3Upg_partition_atomic_sizes {n : ℕ} (c : OrderedFinpartition n)
    (hc : c.length=n) (i : Fin c.length) : c.partSize i=1 := by
  have hs := c3Upg_partition_size_add_length c i
  have hp := c.partSize_pos i
  omega

end CriticalCollapse.Upg277
