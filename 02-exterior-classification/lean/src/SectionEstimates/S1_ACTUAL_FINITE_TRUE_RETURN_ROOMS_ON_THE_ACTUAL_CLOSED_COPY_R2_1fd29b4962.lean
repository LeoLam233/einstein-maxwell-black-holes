import TOD4_TOD5_S1_ACTUAL_REAL_AMBIENT_RETURN_INVERSE_WRITES_ITS_TRUE_AUXILIARY_LOG_SMOOTHLY_ON_ITS_OWN_NATIVE_ROOM
import TOD4_TOD5_S1_ACTUAL_CUTOFF_OF_A_VARYING_TRUE_AUXILIARY_LOG_IS_ONE_SMOOTH_PHYSICAL_DISPLACEMENT
import TOD4_TOD5_S1_ACTUAL_TRUE_COMPACT_COPIED_CARRIER_HAS_GLOBAL_SMOOTH_RETURN_CUTOFFS_WITH_EXACT_MASS_ON_AN_OPEN_NEIGHBORHOOD_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 3300000 in
/-- The true local returns of a single copied compact label set
give one physical smooth displacement via finite genuine cutoffs.
Everywhere on the same closed copy on the open mass-one set, this
vector is exactly the native Log in every active room. Away from
that side, different ambient continuations are allowed. -/
theorem ClassificationInput.actualS1_finite_true_return_charts_glue_one_physical_displacement_with_the_same_copied_side_log
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x) (O : Set M)
    {ι : Type*} (J : Finset ι) (p : ι→M) (R : (j : ι)→ActualS1AuxiliaryLogRoom H V O (p j))
    (C : ι→Set M) (D : Set (M×M))
    (cover : ∀ w∈D,∃ j∈J,w.1∈interior (C j))
    (pair : ∀ w∈D,∀ i∈J,w.1∈C i→w∈(R i).pair)
    (equal : ∀ w∈D,∀ i∈J,∀ j∈J,w.1∈C i→w.1∈C j→(R i).vector w.1 w.2=(R j).vector w.1 w.2)
    (K T : Set M) (Kc : IsCompact K) (KT : K⊆T) (F : T→M)
    (near : ∀ x : T,(x.val,F x)∈D)
    (returns : ∀ x∈K,∃ (U : Set M) (G : M→M),IsOpen U∧x∈U ∧
      ContMDiffOn STModel STModel ∞ G U ∧ ∀ y : T,y.val∈U→G y.val=F y) :
    ∃ (Q : Set M) (W : (x : M)→TVec x),IsOpen Q ∧ K⊆Q ∧
      (∀ q z,z∈(extChartAt STModel q).target→ContDiffAt ℝ ∞ (writtenTime W q) z) ∧
      ∀ (x : T),x.val∈Q→∀ i∈J,x.val∈C i→W x.val=(R i).vector x.val (F x) := by
  classical
  have rooms (x : K) : ∃ (i : ι) (U : Set M) (G : M→M),
      i∈J∧IsOpen U∧x.val∈U∧U⊆interior (C i) ∧
      ContMDiffOn STModel STModel ∞ G U ∧
      (∀ y : T,y.val∈U→G y.val=F y) ∧ ∀ y∈U,(y,G y)∈(R i).pair := by
    let z : T := ⟨x.val,KT x.property⟩
    obtain ⟨i,I,X⟩ := cover (x.val,F z) (near z)
    obtain ⟨A,G,Ao,XA,GS,GE⟩ := returns x.val x.property
    let N := A∩interior (C i)
    have No : IsOpen N := Ao.inter isOpen_interior
    let U := N∩(fun y : M=>(y,G y)) ⁻¹' (R i).pair
    have Uo : IsOpen U := (continuous_id.continuousOn.prodMk (GS.continuousOn.mono inter_subset_left)).isOpen_inter_preimage No (R i).pair_open
    have zU : x.val∈U := by
      refine ⟨⟨XA,X⟩,?_⟩
      change (x.val,G x.val)∈(R i).pair
      rw [GE z XA]
      exact pair _ (near z) i I (interior_subset X)
    exact ⟨i,U,G,I,Uo,zU,fun _ Y=>Y.1.2,GS.mono (fun _ Y=>Y.1.1),
      fun y Y=>GE y Y.1.1,fun _ Y=>Y.2⟩
  choose i U G IJ Uo center UC GS read P using rooms
  let e (j : K) := extChartAt STModel (p (i j))
  let N (j : K) := (e j).target∩(e j).symm ⁻¹' U j
  let v (j : K) := fun z=>( (R (i j)).E.symm (z,e j (G j ((e j).symm z)))).2
  have log (j : K) := (R (i j)).smooth_displacement_of_true_ambient_return (G j) (U j) (Uo j) (GS j) (P j)
  obtain ⟨B,χ,Q,Qo,KQ,χR,mass⟩ := actualS1_true_compact_copy_has_finite_global_smooth_native_return_weights_and_exact_open_mass
    K Kc U Uo center
  have localIndex (x : T) : ∃ i∈J,x.val∈interior (C i) := cover (x.val,F x) (near x)
  choose k kJ kC using localIndex
  let v₀ (x : M) : TVec x :=
    if X : x∈T then (R (k ⟨x,X⟩)).vector x (F ⟨x,X⟩) else 0
  have base (x : T) : v₀ x.val=(R (k x)).vector x.val (F x) := dite_eq_left x.property
  have agree (x : M) (X : x∈Q∩T) (j : K) (J' : j∈B) (NZ : χ j x≠0) :
      chartBackward (p (i j)) x (v j (e j x))=v₀ x := by
    let z : T := ⟨x,X.2⟩
    have xU : x∈U j := (χR j J').2.2.1 (subset_tsupport _ NZ)
    have E := (log j).2.2.2 x xU
    change chartBackward (p (i j)) x (v j (e j x))=(R (i j)).vector x (G j x) at E
    rw [E,read j z xU,base z]
    exact equal (x,F z) (near z) (i j) (IJ j) (k z) (kJ z)
      (interior_subset (UC j xU)) (interior_subset (kC z))
  obtain ⟨WS,WE⟩ := H.actualS1_finite_varying_native_logs_glue_one_smooth_displacement_with_exact_closed_value
    B (fun j=>p (i j)) χ v N (fun j _=>(log j).1) (fun j _=>(log j).2.2.1)
    (fun j J'=>(χR j J').1) (fun j J'=>((χR j J').2.2.1).trans (log j).2.1)
    (Q∩T) v₀ (fun x X=>mass x X.1) agree
  let W := fun x=>∑ j∈B,actualS1CutoffOfNativeDisplacement (p (i j)) (χ j) (v j) x
  refine ⟨Q,W,Qo,KQ,WS,?_⟩
  intro x X j J' C'
  rw [show W x.val=v₀ x.val from WE x.val ⟨X,x.property⟩,base x]
  exact equal (x.val,F x) (near x) (k x) (kJ x) j J' (interior_subset (kC x)) C'

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_finite_true_return_charts_glue_one_physical_displacement_with_the_same_copied_side_log
