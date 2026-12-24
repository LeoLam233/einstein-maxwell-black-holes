import C30RTod5TheActualFieldRowsOfOneSignedPhysicalRoomExtendTheSameOriginalADMElectromagneticAndTwistPotentialsR3
import integration_tod3.RestActualOriginalPhysicalEndReceipt

namespace EMClassification.Tod4
open Set Filter Function Topology Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- The electric and magnetic potentials extend first. The radial
twist row then uses those exact same extended values, as the original
Einstein--Maxwell primitive identity does. All three constants are
fixed by the very same finite positive material slice. -/
theorem c30rTod5_the_raw_radial_readings_of_the_same_original_fields_pay_the_signed_extension_of_its_literal_ADM_receipt_potentials
    {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(D:RestActualOriginalPhysicalEndReceipt H τ)
    {Z:Type}[NormedAddCommGroup Z][NormedSpace ℝ Z][ProperSpace Z]
    (J:ℝ×Z→M)(O:Set Z)(Oo:IsOpen O)(w r₀:ℝ)(rp:0<r₀)(rw:r₀<w)
    (positive:∀x∈Ioo (0:ℝ) w×ˢO,J x∈H.outside)
    (js:∀x∈Ioo (0:ℝ) w×ˢO,MDifferentiableAt 𝓘(ℝ,ℝ×Z) STModel J x)
    (as:ContDiffOn ℝ ∞ (fun z:Z=>D.electric (J (r₀,z))) O)
    (bs:ContDiffOn ℝ ∞ (fun z:Z=>D.magnetic (J (r₀,z))) O)
    (cs:ContDiffOn ℝ ∞ (fun z:Z=>D.twist (J (r₀,z))) O)
    (a b v:ℝ×Z→ℝ)
    (ats:ContDiffOn ℝ ∞ a (Ioo (-w) w×ˢO))
    (bts:ContDiffOn ℝ ∞ b (Ioo (-w) w×ˢO))
    (vts:ContDiffOn ℝ ∞ v (Ioo (-w) w×ˢO))
    (rawA:∀x∈Ioo (0:ℝ) w×ˢO,let n:=mfderiv 𝓘(ℝ,ℝ×Z) STModel J x (1,0)
      a x=H.F (J x) (H.T (J x)) n)
    (rawB:∀x∈Ioo (0:ℝ) w×ˢO,let n:=mfderiv 𝓘(ℝ,ℝ×Z) STModel J x (1,0)
      b x=actualOrientedDual D.orientation H.g H.F (J x) (H.T (J x)) n)
    (rawV:∀x∈Ioo (0:ℝ) w×ˢO,let n:=mfderiv 𝓘(ℝ,ℝ×Z) STModel J x (1,0)
      v x=actualOrientedDual D.orientation H.g
        (actualExteriorOne (fun q=>H.g q (H.T q))) (J x) (H.T (J x)) n) :
    ∃ A B Ψ:ℝ×Z→ℝ,
      ContDiffOn ℝ ∞ A (Ioo (-w) w×ˢO) ∧
      ContDiffOn ℝ ∞ B (Ioo (-w) w×ˢO) ∧
      ContDiffOn ℝ ∞ Ψ (Ioo (-w) w×ˢO) ∧
      EqOn A (D.electric∘J) (Ioo (0:ℝ) w×ˢO) ∧
      EqOn B (D.magnetic∘J) (Ioo (0:ℝ) w×ˢO) ∧
      EqOn Ψ (D.twist∘J) (Ioo (0:ℝ) w×ˢO):=by
  let S:=Ioo (-w) w×ˢO
  have dA(r:ℝ)(hr:r∈Ioo (0:ℝ) w)(z:Z)(hz:z∈O):
      HasDerivAt (fun s=>D.electric (J (s,z))) (a (r,z)) r:=by
    have d:=c30rTod5_the_real_material_radial_column_reads_the_actual_manifold_differential_of_an_original_scalar
      J D.electric r z (js (r,z) ⟨hr,hz⟩) _ (D.dElectric _ (positive (r,z) ⟨hr,hz⟩))
    rwa [←rawA (r,z) ⟨hr,hz⟩] at d
  have dB(r:ℝ)(hr:r∈Ioo (0:ℝ) w)(z:Z)(hz:z∈O):
      HasDerivAt (fun s=>D.magnetic (J (s,z))) (b (r,z)) r:=by
    have d:=c30rTod5_the_real_material_radial_column_reads_the_actual_manifold_differential_of_an_original_scalar
      J D.magnetic r z (js (r,z) ⟨hr,hz⟩) _ (D.dMagnetic _ (positive (r,z) ⟨hr,hz⟩))
    rwa [←rawB (r,z) ⟨hr,hz⟩] at d
  obtain ⟨A,As,Ae,_⟩:=
    c30rTod5_the_actual_radial_differential_and_one_positive_anchor_extend_the_identical_original_scalar_smoothly_to_its_signed_physical_room
      w r₀ rp rw O Oo (D.electric∘J) a as ats dA
  obtain ⟨B,Bs,Be,_⟩:=
    c30rTod5_the_actual_radial_differential_and_one_positive_anchor_extend_the_identical_original_scalar_smoothly_to_its_signed_physical_room
      w r₀ rp rw O Oo (D.magnetic∘J) b bs bts dB
  let k:ℝ×Z→ℝ:=fun x=>v x-2*(A x*b x-B x*a x)
  have ks:ContDiffOn ℝ ∞ k S:=vts.sub (contDiffOn_const.mul ((As.mul bts).sub (Bs.mul ats)))
  have dψ(r:ℝ)(hr:r∈Ioo (0:ℝ) w)(z:Z)(hz:z∈O):
      HasDerivAt (fun s=>D.twist (J (s,z))) (k (r,z)) r:=by
    have d:=c30rTod5_the_real_material_radial_column_reads_the_actual_manifold_differential_of_an_original_scalar
      J D.twist r z (js (r,z) ⟨hr,hz⟩) _ (D.dTwist _ (positive (r,z) ⟨hr,hz⟩))
    have av:A (r,z)=D.electric (J (r,z)):=Ae ⟨hr,hz⟩
    have bv:B (r,z)=D.magnetic (J (r,z)):=Be ⟨hr,hz⟩
    change HasDerivAt (fun s=>D.twist (J (s,z))) (v (r,z)-2*(A (r,z)*b (r,z)-B (r,z)*a (r,z))) r
    have raw₀ : actualCorrectedTwistTwo H D.orientation D.electric D.magnetic (J (r,z)) (H.T (J (r,z)))
          (mfderiv 𝓘(ℝ,ℝ×Z) STModel J (r,z) (1,0))=
        v (r,z)-2*(D.electric (J (r,z))*b (r,z)-D.magnetic (J (r,z))*a (r,z)):=by
      unfold actualCorrectedTwistTwo
      simp only [sub_apply,smul_apply,smul_eq_mul]
      rw [←rawA (r,z) ⟨hr,hz⟩,←rawB (r,z) ⟨hr,hz⟩,←rawV (r,z) ⟨hr,hz⟩]
    rw [av,bv,←raw₀]
    exact d
  obtain ⟨Ψ,Ψs,Ψe,_⟩:=
    c30rTod5_the_actual_radial_differential_and_one_positive_anchor_extend_the_identical_original_scalar_smoothly_to_its_signed_physical_room
      w r₀ rp rw O Oo (D.twist∘J) k cs ks dψ
  exact ⟨A,B,Ψ,As,Bs,Ψs,Ae,Be,Ψe⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_raw_radial_readings_of_the_same_original_fields_pay_the_signed_extension_of_its_literal_ADM_receipt_potentials
