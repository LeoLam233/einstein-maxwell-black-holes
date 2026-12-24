import TOD2_FORWARD_KN_ACTUAL_POSITIVE_RESCALE_OF_THE_ORIGINAL_KILLING_CLOCK_PRESERVES_THE_ENTIRE_CLASSIFICATION_INPUT_ITS_EXACT_DOMAIN_AND_EVERY_ORIGINAL_END_WITHOUT_CHANGING_THE_METRIC_OR_FIELD_M84
import CLASSIFICATION_TARGET_G_R2

/-! Return an exterior classification from the ADM unit clock to the
original physical clock. Only the positive clock scale is multiplied;
the orbit relation on each original event, the distinguished end and its
count, the metric, Maxwell field, actual sphere fluxes and mass stay fixed. -/
namespace EMClassification.Tod4
open Set Filter Function Topology
open Tod3.Recovery
open scoped Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]

/-- These are literally the same equivalence relation on the same
subtype of physical events, not only orbits of the same dimension. -/
theorem c30rTod5_the_positive_marked_stationary_clock_preserves_the_exact_original_orbit_setoid
    (φ:StationaryFlow M)(a:ℝ)(an:a≠0)(D:Set M):
    orbitSetoid (knActualStationaryFlowAtMarkedClock φ a) D=orbitSetoid φ D:=by
  apply Setoid.ext
  intro x y
  change (∃t:ℝ,φ.eval (a*t) x.val=y.val)↔(∃t:ℝ,φ.eval t x.val=y.val)
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨a*t,ht⟩
  · rintro ⟨t,ht⟩
    have time:a*(t/a)=t:=by field_simp
    exact ⟨t/a,time.symm ▸ ht⟩

private def physicalCountAtExactOrbitSetoid
    (D:Set M)(r:Setoid D)(ι:SpaceModel→M)(n:ℕ):Prop:=
  let Q:=Quotient r
  letI:TopologicalSpace Q:=TopologicalSpace.coinduced (Quotient.mk r) inferInstance
  ∃out:TopologicalEnd Q,
    (∀K,∃R:ℝ,∀x:SpaceModel,R<‖x‖→
      ∃h:ι x∈D,Quotient.mk r ⟨ι x,h⟩∈out.side K) ∧
    Nonempty (Fin n≃{e:TopologicalEnd Q//e≠out})

private theorem physicalCountUndoClock
    (φ:StationaryFlow M)(a:ℝ)(an:a≠0){D D':Set M}(same:D'=D)(ι:SpaceModel→M)(n:ℕ)
    (old:physicalCountAtExactOrbitSetoid D' (orbitSetoid (knActualStationaryFlowAtMarkedClock φ a) D') ι n):
    physicalCountAtExactOrbitSetoid D (orbitSetoid φ D) ι n:=by
  subst D'
  exact Eq.mp (congrArg (fun s:Setoid D=>physicalCountAtExactOrbitSetoid D s ι n)
    (c30rTod5_the_positive_marked_stationary_clock_preserves_the_exact_original_orbit_setoid φ a an D)) old

private theorem sameOriginalNormalizedTime
    (H:ClassificationInput (M:=M) (S:=S))(a:ℝ)(ap:0<a)(c:ℝ)
    (old:NormalizesAtEnd (knActualInputAtPositiveMarkedStationaryClock H a ap) c):
    NormalizesAtEnd H (c*a):=by
  refine ⟨mul_pos old.1 ap,?_⟩
  intro ε ep
  obtain ⟨R,hR,near⟩:=old.2 ε ep
  refine ⟨R,hR,?_⟩
  intro x hx
  have z:=near x hx
  change |H.g (H.selectedEnd.ι x) (c • (a • H.T (H.selectedEnd.ι x)))
    (c • (a • H.T (H.selectedEnd.ι x)))+1|<ε at z
  simpa only [mul_smul] using z

/-- Choose no new coordinate functions when only the proof of the
written ambient domain changes. -/
private def useTheSamePhysicalDiffeomorphismOnEqualSource
    {D D':Set M}{E:Set SpaceTimeModel}(same:D'=D)(f:ChartDiffeo D' E):ChartDiffeo D E where
  toFun:=f.toFun
  invFun:=f.invFun
  mapsTo:=same ▸ f.mapsTo
  mapsInv:=same ▸ f.mapsInv
  left_inv:=same ▸ f.left_inv
  right_inv:=f.right_inv
  smooth:=same ▸ f.smooth
  inv_smooth:=f.inv_smooth

theorem c30rTod5_the_actual_complete_exterior_classification_in_its_positive_ADM_clock_returns_to_the_same_original_spacetime_with_the_same_mass_charges_and_end_count
    (H:ClassificationInput (M:=M) (S:=S))(a:ℝ)(ap:0<a):
    ExteriorClassificationConclusion (knActualInputAtPositiveMarkedStationaryClock H a ap)→
      ExteriorClassificationConclusion H:=by
  let H':=knActualInputAtPositiveMarkedStationaryClock H a ap
  change ExteriorClassificationConclusion H'→ExteriorClassificationConclusion H
  intro proof
  have dom:H'.outside=H.outside:=
    kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H a ap H.R
  obtain ⟨out,dist,n,np,ni,qe,qm,m,c,D,charges,mass,models⟩:=proof
  have cnt:physicalCountAtExactOrbitSetoid H'.outside (orbitSetoid H'.flow H'.outside) H.selectedEnd.ι n:=
    ⟨out,dist,ni⟩
  have oldcnt:=physicalCountUndoClock H.flow a ap.ne' dom H.selectedEnd.ι n cnt
  obtain ⟨out₀,dist₀,count₀⟩:=oldcnt
  have t (x:M):c • H'.T x=(c*a) • H.T x:=by
    change c • (a • H.T x)=(c*a) • H.T x
    rw [mul_smul]
  have physicalCharges:ChargesFrom H D qe qm:=by
    have dual:ActualDualOn H'.outside H.g H.F D:=charges.1
    exact ⟨dom ▸ dual,charges.2⟩
  have physicalMass:ReadsRestMassAt H m (c*a):=by
    obtain ⟨norm,R,Rp,O,Oo,inside,R₁,ge,tail,f,axis,amount⟩:=mass
    refine ⟨sameOriginalNormalizedTime H a ap c norm,R,Rp,O,Oo,dom ▸ inside,R₁,ge,tail,f,?_,amount⟩
    intro x hx
    exact (axis x hx).trans (t (f.toFun x))
  refine ⟨out₀,dist₀,n,np,count₀,qe,qm,m,c*a,D,physicalCharges,physicalMass,?_⟩
  rcases models with ⟨one,k,θ,model,ang,deg,readm,re,im⟩|⟨two,P,θ,f,model,deg,localCharges,readm,re,im⟩
  · refine Or.inl ⟨one,k,θ,?_,ang,deg,readm,re,im⟩
    obtain ⟨noMag,norm,f,g,into,li,ri,fs,gs,views⟩:=model
    refine ⟨noMag,sameOriginalNormalizedTime H a ap c norm,f,g,dom ▸ into,dom ▸ li,ri,dom ▸ fs,gs,?_⟩
    intro x hx
    obtain ⟨fx,axis,metric,field⟩:=views x (dom.symm ▸ hx)
    refine ⟨fx,?_,metric,field⟩
    change KNslots (f x) (mfderiv STModel KNLocalModel f x ((c*a) • H.T x))=(1,0,0)
    rw [←t x]
    exact axis
  · let f₀:=useTheSamePhysicalDiffeomorphismOnEqualSource dom f
    refine Or.inr ⟨two,P,θ,f₀,?_,deg,?_,readm,re,im⟩
    · refine ⟨sameOriginalNormalizedTime H a ap c model.1,?_⟩
      intro x hx
      obtain ⟨axis,metric,field⟩:=model.2 x (dom.symm ▸ hx)
      refine ⟨?_,metric,field⟩
      change mfderiv STModel STModel f.toFun x ((c*a) • H.T x)=eAxis 0
      rw [←t x]
      exact axis
    · exact localCharges

#print axioms c30rTod5_the_positive_marked_stationary_clock_preserves_the_exact_original_orbit_setoid
#print axioms c30rTod5_the_actual_complete_exterior_classification_in_its_positive_ADM_clock_returns_to_the_same_original_spacetime_with_the_same_mass_charges_and_end_count
end
end EMClassification.Tod4
