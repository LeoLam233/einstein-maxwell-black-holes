import C30RTod5OneFixedActualPositiveReferenceExtendsTheSameOriginalPotentialThroughASignedRadialRoomByItsOwnPhysicalDerivativeR4
import integration_tod3.StationaryActualFullyNormalizedErnst
import Mathlib.Geometry.Manifold.MFDeriv.Basic

namespace EMClassification.Tod4
open Set Filter Function Topology
open Tod3.StationaryTransform Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- A true scalar consumes its own ambient covector restricted to the
ordinary signed radial chart. No exactness is asserted for an
independently supplied replacement radial leg. -/
theorem c30rTod5_the_real_material_radial_column_reads_the_actual_manifold_differential_of_an_original_scalar
    {Z:Type}[NormedAddCommGroup Z][NormedSpace ℝ Z]
    (J:ℝ×Z→M)(v:M→ℝ)(r:ℝ)(z:Z)
    (Js:MDifferentiableAt 𝓘(ℝ,ℝ×Z) STModel J (r,z))
    (d:TangentSpace STModel (J (r,z))→L[ℝ]ℝ)
    (dv:HasMFDerivAt STModel RModel v (J (r,z)) d):
    HasDerivAt (fun s:ℝ=>v (J (s,z))) (d (mfderiv 𝓘(ℝ,ℝ×Z) STModel J (r,z) (1,0))) r := by
  let I:=𝓘(ℝ,ℝ×Z)
  let E:ℝ→L[ℝ]ℝ×Z:=(ContinuousLinearMap.id ℝ ℝ).prod (0:ℝ→L[ℝ]Z)
  let j:=fun s:ℝ=>(s,z)
  have jDer:HasFDerivAt j E r:=by
    change HasFDerivAt (fun s:ℝ=>(s,z)) E r
    exact (hasFDerivAt_id (𝕜:=ℝ) r).prodMk (hasFDerivAt_const (c:=z) r)
  have jm:HasMFDerivAt RModel I j r E:=jDer.hasMFDerivAt
  have ju:HasMFDerivAt RModel STModel (J∘j) r ((mfderiv I STModel J (r,z)).comp E):=Js.hasMFDerivAt.comp r jm
  have c:HasFDerivAt (v∘J∘j) (d.comp ((mfderiv I STModel J (r,z)).comp E)) r:=
    (dv.comp r ju).hasFDerivAt
  exact c.hasDerivAt

/-- The electric and magnetic potentials extend first. The radial
twist row then uses those exact same extended values, as the original
Einstein--Maxwell primitive identity does. All three constants are
fixed by the very same finite positive material slice. -/
theorem c30rTod5_the_true_radial_rows_of_the_same_original_fields_extend_the_unmodified_three_normalized_ADM_potentials_to_the_signed_material_room
    {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H)
    {Z:Type}[NormedAddCommGroup Z][NormedSpace ℝ Z][ProperSpace Z]
    (J:ℝ×Z→M)(O:Set Z)(Oo:IsOpen O)(w r₀:ℝ)(rp:0<r₀)(rw:r₀<w)
    (positive:∀x∈Ioo (0:ℝ) w×ˢO,J x∈H.outside)
    (js:∀x∈Ioo (0:ℝ) w×ˢO,MDifferentiableAt 𝓘(ℝ,ℝ×Z) STModel J x)
    (as:ContDiffOn ℝ ∞ (fun z:Z=>Q.a (J (r₀,z))) O)
    (bs:ContDiffOn ℝ ∞ (fun z:Z=>Q.b (J (r₀,z))) O)
    (cs:ContDiffOn ℝ ∞ (fun z:Z=>Q.ψ (J (r₀,z))) O)
    (a b v:ℝ×Z→ℝ)
    (ats:ContDiffOn ℝ ∞ a (Ioo (-w) w×ˢO))
    (bts:ContDiffOn ℝ ∞ b (Ioo (-w) w×ˢO))
    (vts:ContDiffOn ℝ ∞ v (Ioo (-w) w×ˢO))
    (rawA:∀x∈Ioo (0:ℝ) w×ˢO,let n:=mfderiv 𝓘(ℝ,ℝ×Z) STModel J x (1,0)
      a x=H.F (J x) (H.T (J x)) n)
    (rawB:∀x∈Ioo (0:ℝ) w×ˢO,let n:=mfderiv 𝓘(ℝ,ℝ×Z) STModel J x (1,0)
      b x=actualOrientedDual Q.o H.g H.F (J x) (H.T (J x)) n)
    (rawV:∀x∈Ioo (0:ℝ) w×ˢO,let n:=mfderiv 𝓘(ℝ,ℝ×Z) STModel J x (1,0)
      actualCorrectedTwistTwo H Q.o Q.a Q.b (J x) (H.T (J x)) n=
        v x-2*(Q.a (J x)*b x-Q.b (J x)*a x)) :
    ∃ A B Ψ:ℝ×Z→ℝ,
      ContDiffOn ℝ ∞ A (Ioo (-w) w×ˢO) ∧
      ContDiffOn ℝ ∞ B (Ioo (-w) w×ˢO) ∧
      ContDiffOn ℝ ∞ Ψ (Ioo (-w) w×ˢO) ∧
      EqOn A (Q.a∘J) (Ioo (0:ℝ) w×ˢO) ∧
      EqOn B (Q.b∘J) (Ioo (0:ℝ) w×ˢO) ∧
      EqOn Ψ (Q.ψ∘J) (Ioo (0:ℝ) w×ˢO):=by
  let S:=Ioo (-w) w×ˢO
  have dA(r:ℝ)(hr:r∈Ioo (0:ℝ) w)(z:Z)(hz:z∈O):
      HasDerivAt (fun s=>Q.a (J (s,z))) (a (r,z)) r:=by
    have d:=c30rTod5_the_real_material_radial_column_reads_the_actual_manifold_differential_of_an_original_scalar
      J Q.a r z (js (r,z) ⟨hr,hz⟩) _ (Q.aDeriv _ (positive (r,z) ⟨hr,hz⟩))
    rwa [←rawA (r,z) ⟨hr,hz⟩] at d
  have dB(r:ℝ)(hr:r∈Ioo (0:ℝ) w)(z:Z)(hz:z∈O):
      HasDerivAt (fun s=>Q.b (J (s,z))) (b (r,z)) r:=by
    have d:=c30rTod5_the_real_material_radial_column_reads_the_actual_manifold_differential_of_an_original_scalar
      J Q.b r z (js (r,z) ⟨hr,hz⟩) _ (Q.bDeriv _ (positive (r,z) ⟨hr,hz⟩))
    rwa [←rawB (r,z) ⟨hr,hz⟩] at d
  obtain ⟨A,As,Ae,_⟩:=
    c30rTod5_the_actual_radial_differential_and_one_positive_anchor_extend_the_identical_original_scalar_smoothly_to_its_signed_physical_room
      w r₀ rp rw O Oo (Q.a∘J) a as ats dA
  obtain ⟨B,Bs,Be,_⟩:=
    c30rTod5_the_actual_radial_differential_and_one_positive_anchor_extend_the_identical_original_scalar_smoothly_to_its_signed_physical_room
      w r₀ rp rw O Oo (Q.b∘J) b bs bts dB
  let k:ℝ×Z→ℝ:=fun x=>v x-2*(A x*b x-B x*a x)
  have ks:ContDiffOn ℝ ∞ k S:=vts.sub (contDiffOn_const.mul ((As.mul bts).sub (Bs.mul ats)))
  have dψ(r:ℝ)(hr:r∈Ioo (0:ℝ) w)(z:Z)(hz:z∈O):
      HasDerivAt (fun s=>Q.ψ (J (s,z))) (k (r,z)) r:=by
    have d:=c30rTod5_the_real_material_radial_column_reads_the_actual_manifold_differential_of_an_original_scalar
      J Q.ψ r z (js (r,z) ⟨hr,hz⟩) _ (Q.twistDeriv _ (positive (r,z) ⟨hr,hz⟩))
    have av:A (r,z)=Q.a (J (r,z)):=Ae ⟨hr,hz⟩
    have bv:B (r,z)=Q.b (J (r,z)):=Be ⟨hr,hz⟩
    change HasDerivAt (fun s=>Q.ψ (J (s,z))) (v (r,z)-2*(A (r,z)*b (r,z)-B (r,z)*a (r,z))) r
    rw [av,bv,←rawV (r,z) ⟨hr,hz⟩]
    exact d
  obtain ⟨Ψ,Ψs,Ψe,_⟩:=
    c30rTod5_the_actual_radial_differential_and_one_positive_anchor_extend_the_identical_original_scalar_smoothly_to_its_signed_physical_room
      w r₀ rp rw O Oo (Q.ψ∘J) k cs ks dψ
  exact ⟨A,B,Ψ,As,Bs,Ψs,Ae,Be,Ψe⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_radial_rows_of_the_same_original_fields_extend_the_unmodified_three_normalized_ADM_potentials_to_the_signed_material_room
