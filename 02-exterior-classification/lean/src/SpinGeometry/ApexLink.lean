import C30RSeatSpin.CapAssembly

/-! The link at every inserted cap centre is the physical angular sphere,
as an actual finite simplicial link (disjointness and union), not merely
an acyclic chain count. The angular points are the same signed weights. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Metric Topology Tod4
open scoped Topology BigOperators
noncomputable section
variable {J:Type*} [Fintype J] [DecidableEq J]

def geometricLink (K:Set (Finset J)) (s:Finset J) : Set (Finset J) :=
  {t|Disjoint t s ∧ t∪s∈K}

def apexLink (K:Set (Finset J)) := geometricLink (coneCells K) {none}

theorem apex_link_point_exact (K:Set (Finset J)) (x:Option J→ℝ) :
    x∈actualSpinBarycentricUnderlying (apexLink K) ↔
      x∈actualSpinBarycentricUnderlying (coneCells K) ∧ x none=0 := by
  constructor
  · rintro ⟨t,⟨ds,u⟩,nn,total,out⟩
    have lower:t⊆t∪{none}:=Finset.subset_union_left
    exact ⟨⟨_,u,nn,total,fun j hj=>out j (fun ht=>hj (lower ht))⟩,
      out none (fun hit=>Finset.disjoint_left.mp ds hit (Finset.mem_singleton_self _))⟩
  · rintro ⟨⟨t,⟨s,hs,inc⟩,nn,total,out⟩,ap⟩
    refine ⟨t.erase none,⟨?_,s,hs,?_⟩,nn,total,?_⟩
    · simp
    · intro j hj
      rcases Finset.mem_union.mp hj with z|z
      · exact inc (Finset.mem_of_mem_erase z)
      · have eq:=Finset.mem_singleton.mp z
        subst j
        exact Finset.mem_insert_self _ _
    · intro j jh
      cases j with
      | none =>exact ap
      | some k =>exact out (some k) (fun m=>jh (Finset.mem_erase.mpr ⟨by simp,m⟩))

def octaApexLinkPoint (u:Angle) : actualSpinBarycentricUnderlying (apexLink actualSpinOctahedralComplex) := by
  let T:=actualBallToTetrahedra
  let w:=T (unitBallMark u)
  refine ⟨w.val,(apex_link_point_exact _ w.val).2 ⟨w.property,?_⟩⟩
  change 1-‖u.val‖=0
  rw [angle_unit,sub_self]

theorem actual_octahedral_apex_link_is_the_whole_same_physical_angular_sphere :
    ∃e:Angle ≃ₜ actualSpinBarycentricUnderlying (apexLink actualSpinOctahedralComplex),
      ∀u:Angle,(e u).val none=0 ∧ (∀j,(e u).val (some j)=
        (actualSpinTheOctahedronHomeomorphismOfTheSamePhysicalAngularSphere u).val j) := by
  let f:=octaApexLinkPoint
  let T:=actualBallToTetrahedra
  have inj:Injective f:=by
    intro u v eq
    have ev:=congrArg Subtype.val eq
    have whole:T (unitBallMark u)=T (unitBallMark v):=Subtype.ext ev
    exact Subtype.ext (congrArg (fun a:CapBall=>a.val) (T.injective whole))
  have sur:Surjective f:=by
    intro w
    obtain ⟨full,ap⟩:=(apex_link_point_exact _ w.val).1 w.property
    let y:OctCap:=⟨w.val,full⟩
    let a:CapBall:=T.symm y
    have whole:T a=y:=T.apply_symm_apply _
    have rv:=congrFun (congrArg Subtype.val whole) none
    change 1-‖a.val‖=w.val none at rv
    have ar:‖a.val‖=1:=by linarith only [rv,ap]
    let u:Angle:=⟨a.val,by simpa only [Metric.mem_sphere,dist_zero_right] using ar⟩
    refine ⟨u,Subtype.ext ?_⟩
    change (T (unitBallMark u)).val=w.val
    exact congrArg Subtype.val whole
  have cb:Continuous unitBallMark:=continuous_subtype_val.subtype_mk _
  have cf:Continuous f:=
    (continuous_subtype_val.comp (T.continuous.comp cb)).subtype_mk _
  let e:=Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f ⟨inj,sur⟩) cf
  refine ⟨e,?_⟩
  intro u
  let n:Angle:=⟨endUnitAxis 0,by simpa only [Metric.mem_sphere,dist_zero_right] using Recovery.actual_recovery_end_axis_norm 0⟩
  exact (solid_apex_and_entire_boundary actualSpinTheOctahedronHomeomorphismOfTheSamePhysicalAngularSphere n).2 u

#print axioms apex_link_point_exact
#print axioms actual_octahedral_apex_link_is_the_whole_same_physical_angular_sphere
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin