import integration_tod3.SpinActualTheSignedOriginalNormalFluxIsAutomaticallyContinuousAndSuppliesEveryTestSpecificIntegrableCollarMajorantForTheGlobalWeakStokesLaw
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinRegularization SpinWeak RestHarmonic SwitchedFlux PairedGeometry EMClassification.PairedFlux
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {M Ω:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M}
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] [T2Space M] [LocallyCompactSpace M]
  [TopologicalSpace Ω] [CompactSpace Ω]

theorem actual_spin_one_compact_family_of_genuine_facial_Maxwell_and_spinor_jets_closes_the_two_global_original_half_weak_Stokes_laws_without_reflecting_either_field
    (U:Set M) (s:M→ℝ) (sc:Continuous s) (ss:restActualSpatialWrittenSmooth A s) (side:U={x|0<s x})
    (ρ:M→M) (v t:M→ℝ) (E Z:M→SpaceModel) (ι:Ω×ℝ→M)
    (cover:∀x∈U,s x≤2→∃y:Ω,ι (y,s x)=x)
    (fixed:∀y,ρ (ι (y,0))=ι (y,0))
    (clock:∀y,t (ι (y,0))=0)
    (tangent:∀y,actualDoubleSwitchedPairing (A:=A) Z s (ι (y,0))=0)
    (openRows:ContinuousOn v U ∧ ContinuousOn (v ∘ ρ) U ∧ ContinuousOn t U ∧ ContinuousOn (actualDoubleSwitchedPairing (A:=A) E s) U ∧ ContinuousOn (actualDoubleSwitchedPairing (A:=A) Z s) U)
    (du dt dz:Ω×ℝ→ℝ) (d:Bool→M→ℝ) (away:∀k x,x∉U→d k x=0):
    let g:=fun y=>(v (ι y))^2
    let f:=fun y=>(v (ρ (ι y)))^2
    let h:=t ∘ ι
    let e:=actualDoubleSwitchedPairing (A:=A) E s ∘ ι
    let z:=actualDoubleSwitchedPairing (A:=A) Z s ∘ ι
    let K:=(univ:Set Ω)×ˢ(Icc (0:ℝ) 2)
    let j:=fun k=>actualSpinPhysicalOriginalHalfSwitchedCurrent U ρ k v t E Z
    (∀a∈({g,f,h,e,z,du,dt,dz}:Set (Ω×ℝ→ℝ)),ContinuousOn a K)→
    (∀y l,l∈Ioo (0:ℝ) 2→HasDerivAt (fun a=>g (y,a)-f (y,a)) (du (y,l)) l ∧ HasDerivAt (fun a=>h (y,a)) (dt (y,l)) l ∧ HasDerivAt (fun a=>z (y,a)) (dz (y,l)) l)→
    (∀k c,restActualSpatialWrittenSmooth A c→HasCompactSupport c→Integrable (actualPiecewiseSwitchedWeightedAt (A:=A) (d k) (j k) c) A.volume)→
    (∀k c,restActualSpatialWrittenSmooth A c→HasCompactSupport c→tsupport c⊆U→(∫x,actualPiecewiseSwitchedWeightedAt (A:=A) (d k) (j k) c x ∂A.volume)=0)→
    ∀k:Bool,ActualPhysicalCompactSwitchStokes (A:=A) (d k) (j k):=by
  intro g f h e z K j reg jets bulk inside
  have seam (y:Ω):g (y,0)=f (y,0) ∧ h (y,0)=0 ∧ z (y,0)=0:=⟨by dsimp only [g,f];rw [fixed],clock y,tangent y⟩
  obtain ⟨B,bn,bnd⟩:=actual_spin_the_two_original_order_seam_fluxes_are_uniformly_linear_using_only_the_original_side_derivatives_and_continuous_boundary_traces 2 g f h e z du dt dz reg (fun y _=>⟨sq_nonneg _,sq_nonneg _⟩) seam jets
  intro k
  have read (x:M) (ux:x∈U):actualDoubleSwitchedPairing (A:=A) (j k) s x=pairedNormalFlux ((if k then v (ρ x) else v x)^2) ((if k then v x else v (ρ x))^2) (t x) (actualDoubleSwitchedPairing (A:=A) E s x) (actualDoubleSwitchedPairing (A:=A) Z s x):=by
    rw [actual_spin_the_native_folded_current_tests_the_true_original_maxwell_fields_only_on_their_own_half,Set.indicator_of_mem ux]
  have nc:ContinuousOn (actualDoubleSwitchedPairing (A:=A) (j k) s) U:=by
    apply ContinuousOn.congr _ (fun x ux=>read x ux)
    obtain ⟨a,b,c,e₀,z₀⟩:=openRows
    have pp (u w:M→ℝ) (uC:ContinuousOn u U) (wC:ContinuousOn w U):ContinuousOn (fun x=>pairedNormalFlux (u x^2) (w x^2) (t x) (actualDoubleSwitchedPairing (A:=A) E s x) (actualDoubleSwitchedPairing (A:=A) Z s x)) U:=by
      have all:ContinuousOn (fun x=>u x^2+w x^2) U:=(uC.pow 2).add (wC.pow 2)
      have dif:ContinuousOn (fun x=>u x^2-w x^2) U:=(uC.pow 2).sub (wC.pow 2)
      have ma:ContinuousOn (fun x=>max (u x^2-w x^2) (t x*(u x^2+w x^2))) U:=
        fun x hx=>(dif x hx).max ((c.mul all) x hx)
      have coeff:ContinuousOn (fun x=>(2:ℝ)*max (u x^2-w x^2) (t x*(u x^2+w x^2))) U:=
        continuousOn_const.mul ma
      exact (coeff.mul e₀).sub (all.mul z₀)
    cases k
    · exact pp v (v ∘ ρ) a b
    · exact pp (v ∘ ρ) v b a
  have az (x:M) (off:x∉U):d k x=0 ∧ j k x=0:=⟨away k x off,by simp [j,actualSpinPhysicalOriginalHalfSwitchedCurrent,off]⟩
  apply actual_spin_the_physical_normal_linear_face_price_and_original_interior_Stokes_produce_the_global_weak_identity_for_each_compact_test s sc ss U side (d k) (j k) az (bulk k) (inside k) nc B bn
  intro x u hx
  obtain ⟨y,eq⟩:=cover x u hx
  have pos:0<s x:=by simpa only [side,Set.mem_ofPred_eq] using u
  have b:=bnd (y,s x) ⟨mem_univ _,pos.le,hx⟩
  rw [read x u]
  cases k
  · simpa [g,f,h,e,z,eq] using b.1
  · simpa [g,f,h,e,z,eq] using b.2
#print axioms actual_spin_one_compact_family_of_genuine_facial_Maxwell_and_spinor_jets_closes_the_two_global_original_half_weak_Stokes_laws_without_reflecting_either_field
end
end EMClassification.Tod3.SpinEnd
