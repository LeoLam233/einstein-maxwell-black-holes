import integration_tod3.SpinMeshActual
import Mathlib.MeasureTheory.Measure.Prod

/-! True full three-dimensional mesh, including every boundary
cell of the given coordinate cube. The half-open convention
is only a null-face bookkeeping choice. -/
namespace EMClassification.Tod3.SpinCompactness
open Set MeasureTheory
open scoped BigOperators
noncomputable section

abbrev CubePoint := (ℝ×ℝ)×ℝ
abbrev CubeIndex (n : ℕ) := (Fin n×Fin n)×Fin n

def trueMeshCube (a c e h : ℝ) (n : ℕ) : Set CubePoint :=
  (Ioc a (meshPoint a h n) ×ˢ Ioc c (meshPoint c h n)) ×ˢ Ioc e (meshPoint e h n)

def trueMeshCell (a c e h : ℝ) {n : ℕ} (k : CubeIndex n) : Set CubePoint :=
  (meshCell a h k.1.1 ×ˢ meshCell c h k.1.2) ×ˢ meshCell e h k.2

theorem actual_intervalMesh_full_cover (a h : ℝ) (n : ℕ)
    (x : ℝ) (hx : x∈Ioc a (meshPoint a h n)) :
    ∃ k : Fin n,x∈meshCell a h k := by
  induction n with
  | zero => simp [meshPoint] at hx
  | succ n ih =>
    by_cases H : x≤meshPoint a h n
    · obtain ⟨i,hi⟩ := ih ⟨hx.1,H⟩
      exact ⟨i.castSucc,hi⟩
    · exact ⟨Fin.last n,⟨lt_of_not_ge H,hx.2⟩⟩

theorem actual_intervalMesh_cell_subset (a h : ℝ) (h0 : 0<h)
    {n : ℕ} (i : Fin n) :
    meshCell a h i⊆Ioc a (meshPoint a h n) := by
  intro y hy
  have hM := (mesh_order (a:=a) h0).monotone
  have lef : a≤meshPoint a h i := by simpa only [meshPoint,Nat.cast_zero,zero_mul,add_zero] using hM (Nat.zero_le i.val)
  exact ⟨lef.trans_lt hy.1,hy.2.trans (hM (Nat.succ_le_of_lt i.isLt))⟩

theorem actual_intervalMesh_cells_disjoint (a h : ℝ) (h0 : 0<h) :
    Pairwise (fun i j : ℕ=>Disjoint (meshCell a h i) (meshCell a h j)) := by
  intro i j ij
  have M := (mesh_order (a:=a) h0).monotone
  rcases Nat.lt_or_gt_of_ne ij with hij|hji
  · exact Set.disjoint_left.mpr (fun x hi hj=>
      not_lt_of_ge (hi.2.trans (M (Nat.succ_le_of_lt hij))) hj.1)
  · exact Set.disjoint_left.mpr (fun x hi hj=>
      not_lt_of_ge (hj.2.trans (M (Nat.succ_le_of_lt hji))) hi.1)

theorem actual_trueMeshCube_cover (a c e h : ℝ) (h0 : 0<h) (n : ℕ) :
    trueMeshCube a c e h n=⋃ k : CubeIndex n,trueMeshCell a c e h k := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := actual_intervalMesh_full_cover a h n x.1.1 hx.1.1
    obtain ⟨j,hj⟩ := actual_intervalMesh_full_cover c h n x.1.2 hx.1.2
    obtain ⟨k,hk⟩ := actual_intervalMesh_full_cover e h n x.2 hx.2
    exact mem_iUnion.mpr ⟨((i,j),k),⟨⟨hi,hj⟩,hk⟩⟩
  · intro hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    exact ⟨⟨actual_intervalMesh_cell_subset a h h0 k.1.1 hk.1.1,
      actual_intervalMesh_cell_subset c h h0 k.1.2 hk.1.2⟩,
      actual_intervalMesh_cell_subset e h h0 k.2 hk.2⟩

theorem actual_trueMeshCube_disjoint (a c e h : ℝ) (h0 : 0<h) (n : ℕ) :
    Pairwise (fun i j : CubeIndex n=>Disjoint (trueMeshCell a c e h i) (trueMeshCell a c e h j)) := by
  intro i j ij
  apply Set.disjoint_left.mpr
  intro x hi hj
  have A : i.1.1=j.1.1 := by
    by_contra ne
    exact Set.disjoint_left.mp (actual_intervalMesh_cells_disjoint a h h0 (fun k=>ne (Fin.ext k))) hi.1.1 hj.1.1
  have B : i.1.2=j.1.2 := by
    by_contra ne
    exact Set.disjoint_left.mp (actual_intervalMesh_cells_disjoint c h h0 (fun k=>ne (Fin.ext k))) hi.1.2 hj.1.2
  have C : i.2=j.2 := by
    by_contra ne
    exact Set.disjoint_left.mp (actual_intervalMesh_cells_disjoint e h h0 (fun k=>ne (Fin.ext k))) hi.2 hj.2
  exact ij (Prod.ext (Prod.ext A B) C)

theorem actual_trueMeshCell_measurable (a c e h : ℝ) (n : ℕ) (k : CubeIndex n) :
    MeasurableSet (trueMeshCell a c e h k) :=
  (measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc

theorem actual_trueMeshCube_ae_partition (a c e h : ℝ) (h0 : 0<h) (n : ℕ) (μ : Measure CubePoint) :
    ∀ᵐ y ∂μ.restrict (trueMeshCube a c e h n),∃ k : CubeIndex n,y∈trueMeshCell a c e h k := by
  have hme : MeasurableSet (trueMeshCube a c e h n) :=
    (measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc
  have z := ae_restrict_mem (μ:=μ) hme
  exact z.mono (fun y hy=>mem_iUnion.mp (actual_trueMeshCube_cover a c e h h0 n ▸ hy))

#print axioms actual_trueMeshCube_cover
#print axioms actual_trueMeshCube_disjoint
#print axioms actual_trueMeshCube_ae_partition
end
end EMClassification.Tod3.SpinCompactness

