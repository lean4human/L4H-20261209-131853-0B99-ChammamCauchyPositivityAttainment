-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Analytic.ChammamCauchyPositivity

theorem wishpool_solution : wishpool_target_prop := by
  intro w
  exact D5.S3.Analytic.ChammamCauchyPositivity.result w
