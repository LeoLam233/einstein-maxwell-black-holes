import TOD4_TOD5_S1_ACTUAL_COMPACT_SHRUNK_VERTICAL_CHARTS_PASTE_ONE_SIGNED_JOINT_MOTION_R3
import TOD4_TOD5_S1_ACTUAL_THE_SIGNED_ORIGINAL_VERTICAL_ON_THE_THICKENING_PAYS_ITS_OWN_RESTART_TRIANGLES_R2
import TOD4_TOD5_S1_ACTUAL_FIRST_TEMPORAL_ROOM_PAYS_A_REAL_LABELLED_NATIVE_FLOW_AND_ITS_OWN_SMOOTH_ODE_GERM_R4

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X ι : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2600000 in
/-- The actual compact source and its genuine physical local
vertical rooms yield one jointly continuous signed motion,
whose chronology is the original physical one and whose
restarts are genuine normalized ODE restarts at the same label.
This consumes no global ambient flow. -/
theorem ClassificationInput.actualS1_its_genuine_native_vertical_rooms_retain_one_original_native_room_on_every_short_trajectory
    (H : ClassificationInput (M:=M) (S:=S))
    (π : X→M) (πC : Continuous π) (τ : X→ℝ) (V : (y : M)→TVec y)
    (K : Set X) (Kc : IsCompact K)
    (N : ι→ActualS1PhysicalTemporalNativeRoom π τ V)
    (U : ι→Set X) (Uo : ∀ i,IsOpen (U i)) (KU : K⊆⋃ i,U i)
    (r : ι→ℝ) (r0 : ∀ i,0<r i) (φ : ι→X×ℝ→X)
    (C : ∀ i,ContinuousOn (φ i) (U i×ˢIcc (-(r i)) (r i)))
    (zero : ∀ i,∀ x∈U i,φ i (x,0)=x)
    (run : ∀ i,∀ x∈U i,∀ t∈Icc (-(r i)) (r i),(N i).readsArc (fun s=>φ i (x,s)) t ∧
      τ (φ i (x,t))=τ x+t ∧
      (t<0→Chronological H.g H.timeDirection (π (φ i (x,t))) (π x))∧
      (0<t→Chronological H.g H.timeDirection (π x) (π (φ i (x,t))))) :
    ∃ (W : Set X) (b : ℝ) (Φ : X×ℝ→X),
      IsOpen W ∧ K⊆W ∧ 0<b ∧ ContinuousOn Φ (W×ˢIcc (-b) b) ∧
      (∀ x∈W,Φ (x,0)=x) ∧ ActualS1RestartVerticalGerm W b Φ ∧
      (∀ x∈W,∃ i : ι,∀ t∈Ioo (-b) b,(N i).readsArc (fun s=>Φ (x,s)) t) ∧
      ∀ x∈W,∀ t∈Icc (-b) b,τ (Φ (x,t))=τ x+t ∧
        (t<0→Chronological H.g H.timeDirection (π (Φ (x,t))) (π x))∧
        (0<t→Chronological H.g H.timeDirection (π x) (π (Φ (x,t)))) := by
  have arcC (i : ι) (x : X) (X : x∈U i) (I : Set ℝ) (IR : I⊆Icc (-(r i)) (r i)) :
      ContinuousOn (fun s=>φ i (x,s)) I :=
    (C i).comp (continuous_const.prodMk continuous_id).continuousOn (fun _ T=>⟨X,IR T⟩)
  have unique (i j : ι) (x : X) (X : x∈U i∩U j) (d : ℝ) (d0 : 0<d)
      (di : d≤r i) (dj : d≤r j)
      (_stays : ∀ t∈Ioo (-d) d,φ i (x,t)∈U i∩U j∧φ j (x,t)∈U i∩U j) :
      ∀ t∈Ioo (-d) d,φ i (x,t)=φ j (x,t) := by
    let I := Ioo (-d) d
    let m (s : ℝ) := φ i (x,s)
    let n (s : ℝ) := φ j (x,s)
    have Io : IsOpen I := isOpen_Ioo
    have h0 : (0:ℝ)∈I := ⟨neg_lt_zero.mpr d0,d0⟩
    have E : m 0=n 0 := (zero i x X.1).trans (zero j x X.2).symm
    have sub (k : ι) (dk : d≤r k) : I⊆Icc (-(r k)) (r k) := by
      intro t T
      exact ⟨(neg_le_neg dk).trans T.1.le,T.2.le.trans dk⟩
    have mc := arcC i x X.1 I (sub i di)
    have nc := arcC j x X.2 I (sub j dj)
    refine actualS1_true_vertical_arcs_on_separated_source_are_unique_from_same_projection_inverse_ode_germ
      I Io isPreconnected_Ioo m n mc nc ?_ 0 h0 E
    intro t T J
    obtain ⟨e,Z,Q,ZS,L,R⟩ := H.actualS1_two_original_native_vertical_arcs_read_one_ode_germ_at_same_source
      π πC τ V (N i) (N j) I I Io Io m n nc
      (fun t T=>(run i x X.1 t (sub i di T)).1) (fun t T=>(run j x X.2 t (sub j dj T)).1) t t T T J
    refine ⟨e,Z,Q,ZS,?_⟩
    filter_upwards [L,R] with u A B
    exact ⟨A.1,B.1,A.2,B.2⟩
  obtain ⟨W,b,Φ,idx,V',J,Wo,KW,b0,FC,F0,WE,sub,Fread⟩ :=
    actualS1_compact_original_vertical_rooms_paste_one_signed_motion_after_shrinking K Kc U Uo KU
      r r0 φ (fun i=>(C i).mono fun _ P=>⟨P.1,Ioo_subset_Icc_self P.2⟩) zero unique
  have select (x : X) (X : x∈W) : ∃ i∈J,x∈V' i := by
    rw [WE] at X
    simpa only [mem_iUnion,exists_prop] using X
  have belongs (i : K) (I : i∈J) (x : X) (X : x∈V' i) : x∈U (idx i) :=
    (sub i I).1 (subset_closure X)
  have TR (i : K) (I : i∈J) : Icc (-b) b⊆Icc (-(r (idx i))) (r (idx i)) := by
    intro t T
    have B := (sub i I).2.le
    exact ⟨(neg_le_neg B).trans T.1,T.2.trans B⟩
  have runF (i : K) (I : i∈J) (x : X) (X : x∈V' i) (t : ℝ) (T : t∈Ioo (-b) b) :
      (N (idx i)).readsArc (fun s=>Φ (x,s)) t := by
    have D := (run (idx i) x (belongs i I x X) t (TR i I (Ioo_subset_Icc_self T))).1
    have E := Fread i I x X t (Ioo_subset_Icc_self T)
    refine ⟨?_,?_⟩
    · change Φ (x,t)∈(N (idx i)).U
      rw [E]
      exact D.1
    change HasDerivAt ((extChartAt STModel (N (idx i)).p)∘π∘(fun s=>Φ (x,s)))
      (actualS1NativeTemporalVelocity τ V (N (idx i)).A (N (idx i)).p
        ((extChartAt STModel (N (idx i)).p) (π (Φ (x,t))))) t
    rw [E]
    apply D.2.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.eventually_mem T] with s S
    exact congrArg ((extChartAt STModel (N (idx i)).p)∘π) (Fread i I x X s (Ioo_subset_Icc_self S))
  refine ⟨W,b,Φ,Wo,KW,b0,FC,F0,?_,?_,?_⟩
  · intro x X y Y t T s S E
    obtain ⟨i,I,X'⟩ := select x X
    obtain ⟨j,J',Y'⟩ := select y Y
    have c : ContinuousOn (fun u=>Φ (y,u)) (Ioo (-b) b) :=
      FC.comp (continuous_const.prodMk continuous_id).continuousOn (fun u U=>⟨Y,Ioo_subset_Icc_self U⟩)
    exact H.actualS1_two_original_native_vertical_arcs_read_one_ode_germ_at_same_source
      π πC τ V (N (idx i)) (N (idx j)) (Ioo (-b) b) (Ioo (-b) b) isOpen_Ioo isOpen_Ioo
      (fun u=>Φ (x,u)) (fun u=>Φ (y,u)) c
      (runF i I x X') (runF j J' y Y') t s T S E
  · intro x X
    obtain ⟨i,I,X'⟩ := select x X
    exact ⟨idx i,runF i I x X'⟩
  · intro x X t T
    obtain ⟨i,I,X'⟩ := select x X
    rw [Fread i I x X' t T]
    exact (run (idx i) x (belongs i I x X') t (TR i I T)).2

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_its_genuine_native_vertical_rooms_retain_one_original_native_room_on_every_short_trajectory
