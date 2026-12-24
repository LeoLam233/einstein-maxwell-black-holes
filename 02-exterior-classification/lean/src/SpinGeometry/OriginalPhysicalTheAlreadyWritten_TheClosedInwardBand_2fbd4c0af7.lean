import integration_tod3.SpinActualSpatialVolumeAtlas

/-! The fixed inward first jet used by the weak Dirac law comes
from the same smooth physical collar in its own real angular chart.
There is no extension of an electromagnetic field to the copy, and
no independent choice of a transverse derivative. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Topology SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

variable {M Ω Y : Type*} [TopologicalSpace M] [TopologicalSpace Ω]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

set_option maxHeartbeats 8500000 in
theorem the_actual_written_open_reflecting_collar_itself_supplies_its_continuous_original_native_radial_first_jet
    (A : ActualSpatialMetricAtlas M) (ι : Ω×ℝ→M) (Q : Set (Ω×ℝ))
    (ordinary : ∀ q∈Q,let p:=ι q
      ∃ (e : OpenPartialHomeomorph Ω Y) (V : Set (Y×ℝ)),q.1∈e.source ∧ IsOpen V ∧
        (e q.1,q.2)∈V ∧
        ContDiffOn ℝ ∞ (fun z=>A.chart p (ι (e.symm z.1,z.2))) V ∧
        ∀ z∈V,ι (e.symm z.1,z.2)∈(A.chart p).source) :
    ∀ q∈Q,let p:=ι q
      ∃ (O : Set (Ω×ℝ)) (k : Ω×ℝ→SpaceModel),IsOpen O ∧ q∈O ∧
        ContinuousOn (A.chart p ∘ ι) O ∧ ContinuousOn k O ∧
        ∀ z∈O,ι z∈(A.chart p).source ∧
          HasDerivAt (fun r=>A.chart p (ι (z.1,r))) (k z) z.2 := by
  intro q hq p
  obtain ⟨e,V,qe,Vo,qV,ws,inside⟩ := ordinary q hq
  let U : Set (Ω×ℝ) := e.source ×ˢ univ
  let x : Ω×ℝ→Y×ℝ := fun z=>(e z.1,z.2)
  let w : Y×ℝ→SpaceModel := fun z=>A.chart p (ι (e.symm z.1,z.2))
  let O := U∩x ⁻¹' V
  have Uo : IsOpen U := e.open_source.prod isOpen_univ
  have xC : ContinuousOn x U :=
    (e.continuousOn.comp continuous_fst.continuousOn (fun z hz=>hz.1)).prodMk continuous_snd.continuousOn
  have Oo : IsOpen O := xC.isOpen_inter_preimage Uo Vo
  have qO : q∈O := ⟨⟨qe,mem_univ _⟩,qV⟩
  have X : MapsTo x O V := fun z hz=>hz.2
  have xOn : ContinuousOn x O := xC.mono (fun _ hz=>hz.1)
  have read (z : Ω×ℝ) (hz : z∈O) : w (x z)=A.chart p (ι z) := by
    change A.chart p (ι (e.symm (e z.1),z.2))=_
    rw [e.left_inv hz.1.1]
  let k : Ω×ℝ→SpaceModel := fun z=>(fderiv ℝ w (x z)) (0,1)
  have wd : ContDiffOn ℝ ∞ (fderiv ℝ w) V := ws.fderiv_of_isOpen Vo (by simp)
  have wc : ContinuousOn (fun z=>(fderiv ℝ w z) (0,1)) V :=
    (wd.clm_apply contDiffOn_const).continuousOn
  have kc : ContinuousOn k O := wc.comp xOn X
  have pairC : ContinuousOn (A.chart p ∘ ι) O :=
    (ws.continuousOn.comp xOn X).congr (fun z hz=>(read z hz).symm)
  refine ⟨O,k,Oo,qO,pairC,kc,fun z hz=>⟨?_,?_⟩⟩
  · have physical := inside (x z) (X hz)
    change ι (e.symm (e z.1),z.2)∈(A.chart p).source at physical
    rwa [e.left_inv hz.1.1] at physical
  · let L : ℝ→L[ℝ](Y×ℝ) := (0:ℝ→L[ℝ]Y).prod (ContinuousLinearMap.id ℝ ℝ)
    have L1 : L 1=(0,1) := by simp [L]
    have lin : HasFDerivAt (fun s : ℝ=>(e z.1,s)) L z.2 := by
      convert (L.hasFDerivAt (x:=z.2)).const_add (e z.1,(0:ℝ)) using 1
      funext s
      simp [L]
    have out : DifferentiableAt ℝ w (x z) :=
      (ws.contDiffAt (Vo.mem_nhds (X hz))).differentiableAt (by simp)
    have d := (out.hasFDerivAt.comp z.2 lin).hasDerivAt
    have same : (w ∘ (fun s : ℝ=>(e z.1,s)))=(fun s=>A.chart p (ι (z.1,s))) := by
      funext s
      change A.chart p (ι (e.symm (e z.1),s))=_
      rw [e.left_inv hz.1.1]
    change HasDerivAt (w ∘ (fun s : ℝ=>(e z.1,s))) ((fderiv ℝ w (x z)) (L 1)) z.2 at d
    rw [same,L1] at d
    exact d

/-- In particular, the analytic weak law uses this very local derivative
on the positive testing part of the original finite band. -/
theorem the_original_fixed_collars_pay_the_exact_radial_jet_hypothesis_of_the_true_two_order_weak_Dirac_law
    (A : ActualSpatialMetricAtlas M) (ι : Ω×ℝ→M) :
    let Q := (univ : Set Ω) ×ˢ Icc (0:ℝ) 2
    (∀ q∈Q,let p:=ι q
      ∃ (e : OpenPartialHomeomorph Ω Y) (V : Set (Y×ℝ)),q.1∈e.source ∧ IsOpen V ∧
        (e q.1,q.2)∈V ∧
        ContDiffOn ℝ ∞ (fun z=>A.chart p (ι (e.symm z.1,z.2))) V ∧
        ∀ z∈V,ι (e.symm z.1,z.2)∈(A.chart p).source) →
    ∀ q∈Q,let p:=ι q
      ∃ (O : Set (Ω×ℝ)) (k : Ω×ℝ→SpaceModel),IsOpen O ∧ q∈O ∧
        ContinuousOn (A.chart p ∘ ι) O ∧ ContinuousOn k O ∧
        ∀ z∈O,z.2∈Ioo (0:ℝ) 2→ι z∈(A.chart p).source ∧
          HasDerivAt (fun r=>A.chart p (ι (z.1,r))) (k z) z.2 := by
  intro Q w q hq p
  obtain ⟨O,k,Oo,qO,c,kc,h⟩ :=
    the_actual_written_open_reflecting_collar_itself_supplies_its_continuous_original_native_radial_first_jet A ι Q w q hq
  exact ⟨O,k,Oo,qO,c,kc,fun z hz _=>h z hz⟩

#print axioms the_actual_written_open_reflecting_collar_itself_supplies_its_continuous_original_native_radial_first_jet
#print axioms the_original_fixed_collars_pay_the_exact_radial_jet_hypothesis_of_the_true_two_order_weak_Dirac_law
end
end EMClassification.Tod3.SpinEnd
