import C30RLead14AngularScaleInvariantClock
import C30RLead14ClosedPathAssemblyR3

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Topology Manifold ContDiff BigOperators
noncomputable section

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

/-- An independently marked end retains its own angular labels.
The two finite constants concern only the true ADM coefficients on
its original switch/model band, not any pre-given family of paths. -/
structure C30RLead14FilledPhysicalBand (A : B→ℝ) (h : ActualFillingWrittenSpatialBlock B)
    (Z : (x : B)→ActualFillingWrittenVector x) (Y : Type*) where
  point : Y→ℝ×ℝ→B
  room : Y→Opens (ℝ×ℝ)
  domain : ∀ p θ r,r∈Icc (0:ℝ) 1→(θ,r)∈room p
  smooth : ∀ p,ContMDiffOn 𝓘(ℝ,ℝ×ℝ) CutModel 1 (point p) (room p)
  speed : ℝ→ℝ
  speedC : Continuous speed
  δ : ℝ
  M : ℝ
  δ0 : 0<δ
  M0 : 0≤M
  truePrices : ∀ p θ r,r∈Icc (0:ℝ) 1 →
    let x := point p (θ,r)
    let J : (ℝ×ℝ)→L[ℝ]SpaceModel := mfderiv 𝓘(ℝ,ℝ×ℝ) CutModel (point p) (θ,r)
    let V := (-speed r) • J (1,0)
    let W := J (0,1)
    filledADMShiftPair (A x) (h x) (Z x) 1 (1,V) (1,V)≤ -δ ∧
    |h x (V+Z x) W+h x W (V+Z x)|≤M ∧ h x W W≤M

set_option maxHeartbeats 0 in
/-- The actual finite family of material bands and their own common
ADM estimates produce the forward and backward pieces required by the
whole closed-filling height proof. No cut values, test functions or
graph solutions are used in producing these paths. -/
theorem c30rLead14_actual_finite_material_collar_cover_pays_the_whole_outer_path_book
    (A : B→ℝ) (h : ActualFillingWrittenSpatialBlock B) (Z : (x : B)→ActualFillingWrittenVector x)
    (K : Set B) {ι : Type*} [Fintype ι] (Y : ι→Type*)
    (Bands : ∀ i,C30RLead14FilledPhysicalBand A h Z (Y i))
    (attached : ∀ (i : ι) (p : Y i) (θ : ℝ),(Bands i).point p (θ,0)∈K)
    (cover : ∀ y,y∈K ∨ ∃ (i : ι) (p : Y i) (θ r : ℝ),r∈Icc (0:ℝ) 1 ∧ (Bands i).point p (θ,r)=y) :
    ∃ D≥0,∀ y,y∈K ∨ ∃ (d : ℝ) (u v : B),0≤d∧d≤D∧u∈K∧v∈K ∧
      Relation.TransGen (actualFillingOriginalSplitPiece A h Z 1) (-d,u) (0,y) ∧
      Relation.TransGen (actualFillingOriginalSplitPiece A h Z 1) (0,y) (d,v) := by
  classical
  let cost (i : ι) := 1+2*(Bands i).M/(Bands i).δ
  have pos (i : ι) : 0<cost i := by
    dsimp only [cost]
    have m := (Bands i).M0
    have d := (Bands i).δ0
    positivity
  let D := ∑ i,cost i
  have D0 : 0≤D := Finset.sum_nonneg (fun i _=>(pos i).le)
  have P (i : ι) : cost i≤D :=
    Finset.single_le_sum (fun j (_ : j∈Finset.univ)=>(pos j).le) (Finset.mem_univ i)
  refine ⟨D,D0,?_⟩
  intro y
  rcases cover y with Y' | ⟨i,p,θ,r,R,E⟩
  · exact Or.inl Y'
  let C := Bands i
  let Ξ := C.point p
  let k := cost i
  have paths := (c30rLead14_radius_dependent_shift_uses_the_same_scale_invariant_clock_for_all_rays
    A h Z Ξ (C.room p) (C.room p).isOpen (C.domain p) (C.smooth p) C.speed C.speedC
    C.δ C.M C.δ0 C.M0 (C.truePrices p)).2
  have rZ : (0:ℝ)∈Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  obtain ⟨phaseIn,f⟩ := paths 0 r rZ R
  obtain ⟨phaseOut,b⟩ := paths r 0 R rZ
  have F := (f (-k) θ).2
  have B' := (b 0 θ).1
  refine Or.inr ⟨k,Ξ (θ-phaseIn,0),Ξ (θ+phaseOut,0),(pos i).le,P i,attached i p _,attached i p _,?_ ,?_⟩
  · have f0 : -k+(1+2*C.M/C.δ)=0 := neg_add_cancel k
    have cc : Ξ (θ,r)=y := E
    rw [f0,cc] at F
    exact Relation.TransGen.single F
  · have cp : 0+(1+2*C.M/C.δ)=k := zero_add k
    have cc : Ξ (θ,r)=y := E
    rw [cp,cc] at B'
    exact Relation.TransGen.single B'

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_actual_finite_material_collar_cover_pays_the_whole_outer_path_book
