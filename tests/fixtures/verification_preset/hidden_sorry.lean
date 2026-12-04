/- Text-level fixture: one real `sorry` on a proof line, one control `sorry`
   inside a string (a known text-classifier false positive, documented by the
   detection_limits in the inventory receipt). -/
theorem fixture_real_sorry : True := by sorry

def fixture_comment_control : String := "the word sorry inside a string is not a proof sorry"
