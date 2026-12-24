import INPUT_FOUNDATION

/-! A genuine flow product gives the literal original orbit
quotient, with the quotient topology, back as its actual
spatial slice. This is used to count the realized model's
ends on the same original stationary orbits. -/
namespace EMClassification.ConverseGlue
open Set Function Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {M B:Type*} [TopologicalSpace M] [TopologicalSpace B]

def actualOriginalStationaryProductOrbitHomeomorph
    (φ:StationaryFlow M) (D:Set M) (F:(ℝ×B)≃ₜ D)
    (A:∀(t:ℝ) (x:ℝ×B),φ.eval t (F x).val=(F (t+x.1,x.2)).val) :
    OrbitSpace φ D≃ₜ B := by
  let π:=Quotient.mk (orbitSetoid φ D)
  let w:=fun x:D=>(F.symm x).2
  have same (x y:D) (h:(orbitSetoid φ D).r x y) : w x=w y := by
    obtain ⟨t,H⟩:=h
    have E : F (t+(F.symm x).1,(F.symm x).2)=y := by
      apply Subtype.ext
      rw [←A t (F.symm x),F.apply_symm_apply]
      exact H
    have K : (t+(F.symm x).1,(F.symm x).2)=F.symm y := by
      rw [←F.symm_apply_apply (t+(F.symm x).1,(F.symm x).2),E]
    have K₀ := congrArg (fun p:ℝ×B=>p.2) K
    exact K₀
  let f:=Quotient.lift w same
  let g:=fun x:B=>π (F (0,x))
  have fπ (x:D):f (π x)=w x:=rfl
  have L (q:OrbitSpace φ D):g (f q)=q := by
    refine Quotient.inductionOn q (fun x=>?_ )
    change π (F (0,w x))=π x
    apply Quotient.sound
    refine ⟨(F.symm x).1,?_⟩
    rw [A,add_zero]
    exact congrArg Subtype.val (F.apply_symm_apply x)
  have R (b:B):f (g b)=b := by
    change (F.symm (F (0,b))).2=b
    rw [F.symm_apply_apply]
  have wC : Continuous w:=continuous_snd.comp F.symm.continuous
  have fC : Continuous f := by
    rw [continuous_def] at wC ⊢
    intro O Op
    change IsOpen (π ⁻¹' (f ⁻¹' O))
    exact wC O Op
  have πC : Continuous π:=continuous_coinduced_rng
  have gC : Continuous g:=πC.comp (F.continuous.comp (continuous_const.prodMk continuous_id))
  exact ⟨⟨f,g,L,R⟩,fC,gC⟩

theorem actual_original_stationary_product_orbit_reads_native_spatial_point
    (φ:StationaryFlow M) (D:Set M) (F:(ℝ×B)≃ₜ D)
    (A:∀(t:ℝ) (x:ℝ×B),φ.eval t (F x).val=(F (t+x.1,x.2)).val)
    (x:ℝ×B) :
    actualOriginalStationaryProductOrbitHomeomorph φ D F A
      (Quotient.mk (orbitSetoid φ D) (F x))=x.2 := by
  change (F.symm (F x)).2=x.2
  rw [F.symm_apply_apply]

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actualOriginalStationaryProductOrbitHomeomorph
#print axioms EMClassification.ConverseGlue.actual_original_stationary_product_orbit_reads_native_spatial_point
